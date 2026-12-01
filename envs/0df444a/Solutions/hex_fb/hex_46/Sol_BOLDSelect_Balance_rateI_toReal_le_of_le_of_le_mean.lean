-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_toReal_le_of_le_of_le_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:47:23.176555+00:00
-- url     : https://prove2.me/submissions/fa64e16c-7a45-43d6-9905-50388734b915

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (z : Fin M)
    (p u w : ℝ) (hP : IsProbabilityMeasure (Fam z p)) (hint : Integrable id (Fam z p))
    (hmean : ∫ t, t ∂(Fam z p) = p) (huw : u ≤ w) (hwp : w ≤ p)
    (hdom : ∀ v ∈ Icc u p, (v, p) ∈ effDom Fam z) :
    (rateI Fam z w p).toReal ≤ (rateI Fam z u p).toReal := by
  have hc := rateI_toReal_convexOn Fam z p hP (Icc u p) (convex_Icc u p)
    (fun v hv => interior_subset (hdom v hv))
  have := hc.le_max_of_mem_Icc ⟨le_rfl, huw.trans hwp⟩ ⟨huw.trans hwp, le_rfl⟩ ⟨huw, hwp⟩
  rw [rateI_self_eq_zero Fam z p hP hint hmean, EReal.toReal_zero] at this
  rwa [max_eq_left (EReal.toReal_nonneg (rateI_nonneg Fam z u p hP))] at this
