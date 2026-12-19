-- Prove2me | solution 1 for ProperEqExtensive.Sec4.adjust_preserves_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:37:29.211312+00:00
-- url     : https://prove2.me/submissions/48c4e5e1-493d-4201-8112-d3cc1cba5a4c

import Mathlib

namespace ProperEqExtensive.Sec4

theorem adjust_preserves_mean' {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (V T B : Finset E) (hT : T ⊆ V) (hB : B ⊆ V) (c : E → E → ℝ)
    (hcomb : ∀ s ∈ T, s = ∑ b ∈ B, c s b • b) (hsum : ∀ s ∈ T, ∑ b ∈ B, c s b = 1)
    (lam α : E → ℝ) :
    ∑ v ∈ V, (lam v + ∑ s ∈ T, α s * ((if v = s then 1 else 0) - if v ∈ B then c s v else 0)) • v =
        ∑ v ∈ V, lam v • v ∧
      ∑ v ∈ V, (lam v + ∑ s ∈ T, α s * ((if v = s then 1 else 0) - if v ∈ B then c s v else 0)) =
        ∑ v ∈ V, lam v := by
  -- inner sums over `V` of the indicator parts
  have hδ : ∀ s ∈ T, ∑ v ∈ V, (if v = s then (1 : ℝ) else 0) • v = s := by
    intro s hs
    simp [ite_smul, Finset.sum_ite_eq', hT hs]
  have hδ' : ∀ s ∈ T, ∑ v ∈ V, (if v = s then (1 : ℝ) else 0) = 1 := by
    intro s hs
    simp [Finset.sum_ite_eq', hT hs]
  have hBv : ∀ s, ∑ v ∈ V, (if v ∈ B then c s v else 0) • v = ∑ b ∈ B, c s b • b := by
    intro s
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB]
  have hBs : ∀ s, ∑ v ∈ V, (if v ∈ B then c s v else 0) = ∑ b ∈ B, c s b := by
    intro s
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB]
  constructor
  · simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul]
    rw [Finset.sum_comm]
    have : ∀ s ∈ T, ∑ v ∈ V, (α s * ((if v = s then 1 else 0) - if v ∈ B then c s v else 0)) • v
        = 0 := by
      intro s hs
      simp only [mul_smul, sub_smul, smul_sub, ← Finset.smul_sum, Finset.sum_sub_distrib]
      rw [hδ s hs, hBv s, ← hcomb s hs, sub_self]
    rw [Finset.sum_eq_zero this, add_zero]
  · rw [Finset.sum_add_distrib, Finset.sum_comm]
    have : ∀ s ∈ T, ∑ v ∈ V, α s * ((if v = s then 1 else 0) - if v ∈ B then c s v else 0) = 0 := by
      intro s hs
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hδ' s hs, hBs s, hsum s hs, sub_self, mul_zero]
    rw [Finset.sum_eq_zero this, add_zero]

end ProperEqExtensive.Sec4

theorem solution {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (V T B : Finset E) (hT : T ⊆ V) (hB : B ⊆ V) (c : E → E → ℝ)
    (hcomb : ∀ s ∈ T, s = ∑ b ∈ B, c s b • b) (hsum : ∀ s ∈ T, ∑ b ∈ B, c s b = 1)
    (lam α : E → ℝ) :
    ∑ v ∈ V, (lam v + ∑ s ∈ T, α s * ((if v = s then 1 else 0) - if v ∈ B then c s v else 0)) • v =
        ∑ v ∈ V, lam v • v ∧
      ∑ v ∈ V, (lam v + ∑ s ∈ T, α s * ((if v = s then 1 else 0) - if v ∈ B then c s v else 0)) =
        ∑ v ∈ V, lam v :=
  ProperEqExtensive.Sec4.adjust_preserves_mean' V T B hT hB c hcomb hsum lam α
