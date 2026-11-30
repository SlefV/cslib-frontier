/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger, Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger, Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Bounded evaluation of a structured loop

The generic structured interpreter and the Word-RAM interpreters run loops on different state
types. `evalLoop` counts two control instructions per iteration and accepts the cost of the exit
test, which depends on the way the loop is assembled. The fuel bounds the number of iterations.
-/

public section

namespace Cslib.Program

/-- Run `body` while `continues` holds, allowing at most `fuel` iterations. An exhausted loop
can still exit. A fault in the body or a further iteration without fuel returns `none`. -/
@[expose, specialize] def evalLoop {α : Type*} (continues : α → Prop) [DecidablePred continues]
    (exit : ℕ) (body : α → Option (α × ℕ)) : ℕ → α → Option (α × ℕ)
  | 0, x => if continues x then none else some (x, exit)
  | fuel + 1, x =>
    if continues x then do
      let y ← body x
      (evalLoop continues exit body fuel y.1).map fun z => (z.1, y.2 + z.2 + 2)
    else some (x, exit)

/-- A successful loop evaluation satisfies any execution relation closed under its exit and
iteration rules. -/
theorem of_evalLoop {α : Type*} {continues : α → Prop} [DecidablePred continues] {exit : ℕ}
    {body : α → Option (α × ℕ)} {R : α → α → ℕ → Prop}
    (hexit : ∀ {x}, ¬continues x → R x x exit)
    (hiter : ∀ {x y z m n}, continues x → body x = some (y, m) → R y z n → R x z (m + n + 2))
    {fuel : ℕ} {x y : α} {n : ℕ} (h : evalLoop continues exit body fuel x = some (y, n)) :
    R x y n := by
  induction fuel generalizing x y n with
  | zero =>
    simp only [evalLoop] at h
    split at h
    · cases h
    · next ht => cases h; exact hexit ht
  | succ fuel ih =>
    simp only [evalLoop] at h
    split at h
    · next ht =>
      obtain ⟨⟨x₁, m⟩, hb, hrest⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨_, _⟩, hl, he⟩ := Option.map_eq_some_iff.1 hrest
      cases he
      exact hiter ht hb (ih hl)
    · next ht => cases h; exact hexit ht

/-- Changing the state representation commutes with loop evaluation if the tests agree and
each body step commutes with that change, including faults and instruction counts. -/
theorem map_evalLoop {α β : Type*} (f : α → β) {p : α → Prop} {q : β → Prop}
    [DecidablePred p] [DecidablePred q] (htest : ∀ x, p x ↔ q (f x))
    {body : α → Option (α × ℕ)} {body' : β → Option (β × ℕ)}
    (hbody : ∀ x, (body x).map (Prod.map f id) = body' (f x)) (exit fuel : ℕ) (x : α) :
    (evalLoop p exit body fuel x).map (Prod.map f id) = evalLoop q exit body' fuel (f x) := by
  induction fuel generalizing x with
  | zero =>
    simp only [evalLoop, htest x]
    split <;> rfl
  | succ fuel ih =>
    simp only [evalLoop, htest x]
    split
    · rw [← hbody x]
      cases body x with
      | none => rfl
      | some ym => simp [Option.bind_eq_bind, ← ih ym.1, Option.map_map, Function.comp_def]
    · rfl

end Cslib.Program
