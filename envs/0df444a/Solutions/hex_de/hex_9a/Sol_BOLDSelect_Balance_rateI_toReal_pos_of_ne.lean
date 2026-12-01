-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_toReal_pos_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:48:20.750698+00:00
-- url     : https://prove2.me/submissions/4821c25b-f3c7-4060-b273-1d91c26fc83d

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_fb.hex_46.Thm_BOLDSelect_Balance_rateI_toReal_le_of_le_of_le_mean
import Theorems.hex_7a.hex_31.Thm_BOLDSelect_Balance_rateI_toReal_le_of_mean_le_of_le

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA3 : Assumption3 Fam) (z x' : Fin M) (p v : ℝ)
    (hP : IsProbabilityMeasure (Fam z p)) (hp : p ∈ Θ z) (hv : v ∈ Ioo (a x') (b x'))
    (hne : v ≠ p) : 0 < (rateI Fam z v p).toReal := by
  -- vanishing of a derivative contradicts Assumptions 3 and 1
  have contra : ∀ v' ∈ Icc (a x') (b x'), v' ≠ p → rateD Fam z v' p = 0 → False := by
    intro v' hv' hne' hD
    obtain ⟨C, hC, h3⟩ := hA3 x' z
    have hv'Θ : v' ∈ Θ x' := (hΘ.1 x').2.2.1 hv'
    have d1 : (p, v') ∈ effDom Fam x' := hΘ.2.2 x' z v' hv'Θ p hp p right_mem_uIcc
    have d2 : (v', p) ∈ effDom Fam z := hΘ.2.2 z x' p hp v' hv'Θ v' right_mem_uIcc
    have := h3 p v' (Ne.symm hne') d1 d2
    rw [hD, abs_zero, mul_zero] at this
    have hpos := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne'))
    obtain ⟨c, hc, h1⟩ := hA1 x' (|p - v'| / 2) (by positivity)
    have := (h1 v' hv' p (by linarith)).2 d1
    linarith [abs_nonneg (rateD Fam x' p v')]
  have hvΘ : v ∈ Θ x' := (hΘ.1 x').2.2.1 (Ioo_subset_Icc_self hv)
  obtain ⟨hint, hmean⟩ := hΘ.2.1 z p hp
  have h0 := EReal.toReal_nonneg (rateI_nonneg Fam z v p hP)
  refine lt_of_le_of_ne h0 fun heq => ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdom : ∀ w ∈ Icc v p, (w, p) ∈ effDom Fam z := fun w hw =>
      hΘ.2.2 z x' p hp v hvΘ w (by rw [uIcc_comm, uIcc_of_le hlt.le]; exact hw)
    have hzero : ∀ w ∈ Icc v p, (rateI Fam z w p).toReal = 0 := fun w hw =>
      le_antisymm (heq ▸ rateI_toReal_le_of_le_of_le_mean Fam z p v w hP hint hmean hw.1 hw.2 hdom)
        (EReal.toReal_nonneg (rateI_nonneg Fam z w p hP))
    set m := min ((p - v) / 2) ((b x' - v) / 2)
    have hm1 := min_le_left ((p - v) / 2) ((b x' - v) / 2)
    have hm2 := min_le_right ((p - v) / 2) ((b x' - v) / 2)
    have hm : 0 < m := lt_min (by linarith) (by linarith [hv.2])
    have hD : rateD Fam z (v + m) p = 0 := by
      unfold rateD
      have : (fun w => (rateI Fam z w p).toReal) =ᶠ[𝓝 (v + m)] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (show v < v + m by linarith) (show v + m < p by linarith)]
          with w hw
        exact hzero w ⟨hw.1.le, hw.2.le⟩
      rw [this.deriv_eq, deriv_const]
    exact contra (v + m) ⟨by linarith [hv.1], by linarith⟩ (by linarith) hD
  · have hdom : ∀ w ∈ Icc p v, (w, p) ∈ effDom Fam z := fun w hw =>
      hΘ.2.2 z x' p hp v hvΘ w (by rw [uIcc_of_le hgt.le]; exact hw)
    have hzero : ∀ w ∈ Icc p v, (rateI Fam z w p).toReal = 0 := fun w hw =>
      le_antisymm (heq ▸ rateI_toReal_le_of_mean_le_of_le Fam z p v w hP hint hmean hw.1 hw.2 hdom)
        (EReal.toReal_nonneg (rateI_nonneg Fam z w p hP))
    set m := min ((v - p) / 2) ((v - a x') / 2)
    have hm1 := min_le_left ((v - p) / 2) ((v - a x') / 2)
    have hm2 := min_le_right ((v - p) / 2) ((v - a x') / 2)
    have hm : 0 < m := lt_min (by linarith) (by linarith [hv.1])
    have hD : rateD Fam z (v - m) p = 0 := by
      unfold rateD
      have : (fun w => (rateI Fam z w p).toReal) =ᶠ[𝓝 (v - m)] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (show p < v - m by linarith) (show v - m < v by linarith)]
          with w hw
        exact hzero w ⟨hw.1.le, hw.2.le⟩
      rw [this.deriv_eq, deriv_const]
    exact contra (v - m) ⟨by linarith, by linarith [hv.2]⟩ (by linarith) hD
