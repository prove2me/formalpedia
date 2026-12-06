-- Prove2me | solution 1 for PvsNP.same_value_writes_preserve_an_injective_mirror
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:48.070923+00:00
-- url     : https://prove2.me/submissions/bf6aa1c7-6079-46cb-b88a-94cc46927534

import Mathlib

set_option autoImplicit false

namespace PvsNP.MirroredWriteSlice

variable {Left Right Value : Type*} [DecidableEq Left] [DecidableEq Right]

def pairedWrite (mirror : Left → Right) (mem : (Left → Value) × (Right → Value))
    (request : Left × Value) : (Left → Value) × (Right → Value) :=
  (Function.update mem.1 request.1 request.2,
    Function.update mem.2 (mirror request.1) request.2)

theorem paired_write_preserves (mirror : Left → Right) (inj : Function.Injective mirror)
    (mem : (Left → Value) × (Right → Value)) (request : Left × Value) (a : Left)
    (known : a = request.1 ∨ mem.1 a = mem.2 (mirror a)) :
    (pairedWrite mirror mem request).1 a = (pairedWrite mirror mem request).2 (mirror a) := by
  by_cases changed : a = request.1
  · subst a
    simp [pairedWrite]
  · have notChangedRight : mirror a ≠ mirror request.1 := fun same => changed (inj same)
    simpa only [pairedWrite, Function.update_of_ne changed, Function.update_of_ne notChangedRight]
      using known.resolve_left changed

/-- A paired write proves equality at the modified pair and preserves the
old equality assertions elsewhere, for any sequence of hidden values. -/
theorem paired_fold_agrees (mirror : Left → Right) (inj : Function.Injective mirror)
    (mem : (Left → Value) × (Right → Value)) (writes : List (Left × Value)) (a : Left)
    (known : a ∈ writes.map Prod.fst ∨ mem.1 a = mem.2 (mirror a)) :
    (writes.foldl (pairedWrite mirror) mem).1 a =
      (writes.foldl (pairedWrite mirror) mem).2 (mirror a) := by
  induction writes generalizing mem with
  | nil =>
      exact known.resolve_left (by simp)
  | cons first remaining ih =>
      simp only [List.map_cons, List.mem_cons] at known
      refine ih (pairedWrite mirror mem first) ?_
      rcases known with ⟨atHead | inTail⟩ | initially
      · exact Or.inr (paired_write_preserves mirror inj mem first a (Or.inl atHead))
      · exact Or.inl inTail
      · exact Or.inr (paired_write_preserves mirror inj mem first a (Or.inr initially))

end PvsNP.MirroredWriteSlice

theorem solution {Left Right Value : Type} [DecidableEq Left] [DecidableEq Right]
    (mirror : Left → Right) (inj : Function.Injective mirror)
    (mem : (Left → Value) × (Right → Value)) (writes : List (Left × Value)) (a : Left)
    (known : a ∈ writes.map Prod.fst ∨ mem.1 a = mem.2 (mirror a)) :
    let update := fun (s : (Left → Value) × (Right → Value)) (request : Left × Value) =>
      (Function.update s.1 request.1 request.2,
        Function.update s.2 (mirror request.1) request.2)
    (writes.foldl update mem).1 a = (writes.foldl update mem).2 (mirror a) := by
  exact PvsNP.MirroredWriteSlice.paired_fold_agrees mirror inj mem writes a known
