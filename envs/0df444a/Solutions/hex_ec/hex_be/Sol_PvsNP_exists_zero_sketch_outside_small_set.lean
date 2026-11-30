-- Prove2me | solution 1 for PvsNP.exists_zero_sketch_outside_small_set
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:13:39.194612+00:00
-- url     : https://prove2.me/submissions/57f76495-0c9e-41df-8908-6c38c65d7520

import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

set_option autoImplicit false

theorem solution
    {Input Output : Type} [AddGroup Input] [AddGroup Output]
    [Fintype Input] [Fintype Output] [DecidableEq Input]
    (sketch : Input →+ Output) (forbidden : Finset Input)
    (small : Fintype.card Output * forbidden.card < Fintype.card Input) :
    ∃ x, sketch x = 0 ∧ x ∉ forbidden := by
  classical
  by_contra! covered
  let representative (y : Output) : Input :=
    if realized : ∃ x, sketch x = y then Classical.choose realized else 0
  have rep (x : Input) : sketch (representative (sketch x)) = sketch x := by
    have realized : ∃ a, sketch a = sketch x := ⟨x, rfl⟩
    simpa only [representative, dif_pos realized] using Classical.choose_spec realized
  let code (x : Input) : Output × forbidden :=
    ⟨sketch x, ⟨x - representative (sketch x), covered _ (by rw [map_sub, rep, sub_self])⟩⟩
  have injective : Function.Injective code := by
    intro x y equal
    have sameSketch : sketch x = sketch y := congrArg Prod.fst equal
    have sameDifference : x - representative (sketch x) = y - representative (sketch y) :=
      congrArg (fun p : Output × forbidden => p.2.val) equal
    rw [sameSketch] at sameDifference
    exact sub_left_injective sameDifference
  have bound := Fintype.card_le_of_injective code injective
  rw [Fintype.card_prod, Fintype.card_coe] at bound
  exact (not_le_of_gt small) bound

#print axioms solution
