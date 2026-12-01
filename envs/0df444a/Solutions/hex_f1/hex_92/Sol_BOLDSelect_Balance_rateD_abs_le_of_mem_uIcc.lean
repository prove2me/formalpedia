-- Prove2me | solution 1 for BOLDSelect.Balance.rateD_abs_le_of_mem_uIcc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:54:02.004475+00:00
-- url     : https://prove2.me/submissions/ac82932d-8d11-4f1e-ab64-7e55425c6739

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_0d.hex_49.Thm_BOLDSelect_Balance_rateD_nonpos_of_le
import Theorems.hex_76.hex_b5.Thm_BOLDSelect_Balance_rateD_nonneg_of_ge

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (z : Fin M) (p w u : ℝ)
    (hP : IsProbabilityMeasure (Fam z p)) (hint : Integrable id (Fam z p))
    (hmean : ∫ t, t ∂(Fam z p) = p) (hdom : ∀ v ∈ uIcc w p, (v, p) ∈ effDom Fam z)
    (hu : u ∈ uIcc w p) : |rateD Fam z u p| ≤ |rateD Fam z w p| := by
  rcases le_total w p with h | h
  · rw [uIcc_of_le h] at hdom hu
    have hc := rateI_toReal_convexOn Fam z p hP (Icc w p) (convex_Icc w p)
      (fun v hv => interior_subset (hdom v hv))
    have hmono := hc.monotoneOn_deriv
      (fun v hv => rateI_differentiableAt_of_mem_effDom Fam z v p hP (hdom v hv))
    have h1 : rateD Fam z w p ≤ rateD Fam z u p := hmono ⟨le_rfl, h⟩ hu hu.1
    have h2 : rateD Fam z u p ≤ 0 := rateD_nonpos_of_le Fam z p hP hint hmean u hu.2
      (fun v hv => hdom v ⟨hu.1.trans hv.1, hv.2⟩)
    rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  · rw [uIcc_of_ge h] at hdom hu
    have hc := rateI_toReal_convexOn Fam z p hP (Icc p w) (convex_Icc p w)
      (fun v hv => interior_subset (hdom v hv))
    have hmono := hc.monotoneOn_deriv
      (fun v hv => rateI_differentiableAt_of_mem_effDom Fam z v p hP (hdom v hv))
    have h1 : rateD Fam z u p ≤ rateD Fam z w p := hmono hu ⟨h, le_rfl⟩ hu.2
    have h2 : 0 ≤ rateD Fam z u p := rateD_nonneg_of_ge Fam z p hP hint hmean u hu.1
      (fun v hv => hdom v ⟨hv.1, hv.2.trans hu.2⟩)
    rw [abs_of_nonneg h2, abs_of_nonneg (h2.trans h1)]; linarith

