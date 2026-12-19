-- Prove2me | solution 1 for BoundedRandDistortion.lemma_7_2_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:03:45.863087+00:00
-- url     : https://prove2.me/submissions/0ef3b4c0-e1b3-49d6-ada1-96c654090413

import Definitions.hex_cf.hex_94.Def_BoundedRandDistortion_IsStronglyConsistent

open BoundedRandDistortion

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (α β : ℝ) (hα : 0 ≤ α)
    (h : rFun E B (α * Rint E B) < β) :
    IsStronglyConsistent E B α β := by
  classical
  intro a b hab
  have hR : 0 ≤ Rint E B := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro t _
    unfold rFun voterFrac
    rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Finset.card_le_univ _
  by_contra! hbad
  have hne : a ≠ b := by
    rintro rfl
    rw [sub_self] at hbad
    exact (not_lt_of_ge (mul_nonneg hα hR)) hbad
  rw [sPair, if_neg hne] at hab
  unfold rFun at h
  suffices hsum : ∀ P Q : V → Prop, (∀ v, P v → Q v → False) →
      voterFrac V P + voterFrac V Q ≤ 1 by
    exact (not_le_of_gt (h.trans_le hab)) (le_sub_iff_add_le'.mpr
      (hsum _ _ (fun v hv hv' => (not_le_of_gt hbad) (hv a b hv'))))
  intro P Q hdis
  have hd : Disjoint (Finset.univ.filter P) (Finset.univ.filter Q) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hv'
    exact hdis v (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
  have hcard : (Finset.univ.filter P).card + (Finset.univ.filter Q).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_univ _
  have hsum : ((Finset.univ.filter P).card : ℝ) / Fintype.card V +
      ((Finset.univ.filter Q).card : ℝ) / Fintype.card V ≤ 1 := by
    rw [← add_div, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hcard
  exact hsum
