-- Prove2me | solution 1 for Noba2021.Bridges.finiteHorizonCashBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:25:51.301162+00:00
-- url     : https://prove2.me/submissions/c61c6719-6879-4e5b-b0f1-df43d9f56bfb

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_2e.hex_26.Thm_Noba2021_Bridges_cashHorizonNegativeNull
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) :
    let V := ∫⁻ t in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure A)
    ENNReal.ofReal (Real.exp (-q*(T:ℝ))) * ENNReal.ofReal (A T) ≤ V ∧ V ≤ ENNReal.ofReal (A T) := by
  dsimp only
  obtain ⟨B,hB0,hBA,hμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm h0 hr
  have hlim : Tendsto B atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0:ℝ)).mono (fun t ht => (hB0 t ht).symm))
  let C := ENNReal.ofReal (Real.exp (-q*(T:ℝ)))
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  have hmeasure : pathMeasure A (Icc 0 (T:ℝ)) = ENNReal.ofReal (A T) := by
    have H := Noba2021.Bridges.cashHorizonNegativeNull A hm h0 hr (T:ℝ)
    have he := congrArg (fun μ : Measure ℝ => μ univ) H
    simp only [Measure.restrict_apply_univ] at he
    rw [← he,← hμ,B.measure_Iic hlim,sub_zero,hBA]
  change C * ENNReal.ofReal (A T) ≤ (∫⁻ t in Icc (0:ℝ) T, f t ∂(pathMeasure A)) ∧ _
  constructor
  · calc
      _ = ∫⁻ _ in Icc (0:ℝ) (T:ℝ), C ∂(pathMeasure A) := by
        rw [lintegral_const, Measure.restrict_apply_univ,hmeasure]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hq)))
  · calc
      _ ≤ ∫⁻ _ in Icc (0:ℝ) (T:ℝ), (1:ℝ≥0∞) ∂(pathMeasure A) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have h := ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht.1))
        simpa [f] using h
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,one_mul,hmeasure]
