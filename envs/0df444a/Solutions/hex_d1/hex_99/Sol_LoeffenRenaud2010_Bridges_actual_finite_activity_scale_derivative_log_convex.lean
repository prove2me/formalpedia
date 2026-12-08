-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_activity_scale_derivative_log_convex
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:43:23.75379+00:00
-- url     : https://prove2.me/submissions/39e9f889-3e04-4321-a657-b30d8e4578ad

import Theorems.hex_f2.hex_d7.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_scale_renewal
import Theorems.hex_24.hex_93.Thm_LoeffenRenaud2010_Bridges_finite_activity_renewal_kernel_data
import Theorems.hex_c2.hex_ec.Thm_LoeffenRenaud2010_Bridges_scale_derivative_from_renewal_series
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν))
    (hσ : X.σ = 0) (hfinite : X.ν (Iio (0 : ℝ)) < ⊤) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) := by
  have hvar : ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂X.ν < ⊤ := by
    calc
      _ ≤ ∫⁻ _ in Ioo (-1 : ℝ) 0, (1 : ENNReal) ∂X.ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Ioo] with y hy
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [abs_of_neg hy.2]; linarith [hy.1])
      _ ≤ X.ν (Iio 0) := by simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]; exact measure_mono Ioo_subset_Iio_self
      _ < ⊤ := hfinite
  have hc : 0 < X.drift := lt_of_not_ge (fun h => hX ⟨⟨hσ,hvar⟩,Or.inl h⟩)
  obtain ⟨hF,hMeas,hBound,hLap⟩ := LoeffenRenaud2010.Bridges.finite_activity_renewal_kernel_data X.ν q X.drift hq hc hfinite hlc
  exact LoeffenRenaud2010.Bridges.scale_derivative_from_renewal_series _ W X.drift hc hMeas hF hBound hLap
    (LoeffenRenaud2010.Bridges.actual_finite_activity_scale_renewal X q hq W hW hσ hfinite hc hlc)
