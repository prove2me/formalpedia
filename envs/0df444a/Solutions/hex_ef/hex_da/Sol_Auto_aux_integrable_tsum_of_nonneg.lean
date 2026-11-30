-- Prove2me | solution 1 for Auto.aux_integrable_tsum_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:01:26.599382+00:00
-- url     : https://prove2.me/submissions/debea5ff-c7e3-46bb-a074-44875adc5aaf

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    {ι α : Type*} [Countable ι] [MeasurableSpace α] {μ : Measure α}
    (f : ι → α → ℝ)
    (hmeas : ∀ k, Measurable (f k))
    (hnonneg : ∀ k x, 0 ≤ f k x)
    (hsum : ∀ x, Summable (fun k => f k x))
    (hint : ∀ k, Integrable (f k) μ)
    (hintsum : Summable (fun k => ∫ x, f k x ∂μ)) :
    Integrable (fun x => ∑' k, f k x) μ := by
  refine ⟨(Measurable.tsum hmeas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc
    ∫⁻ x, ENNReal.ofReal ‖∑' k, f k x‖ ∂μ =
        ∫⁻ x, ∑' k, ENNReal.ofReal (f k x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k => hnonneg k x)]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => hnonneg k x) (hsum x)]
    _ = ∑' k, ∫⁻ x, ENNReal.ofReal (f k x) ∂μ :=
      lintegral_tsum fun k => (hmeas k).aemeasurable.ennreal_ofReal
    _ = ∑' k, ENNReal.ofReal (∫ x, f k x ∂μ) := by
      apply tsum_congr
      intro k
      exact (ofReal_integral_eq_lintegral_ofReal (hint k)
        (ae_of_all _ fun x => hnonneg k x)).symm
    _ < ∞ := hintsum.tsum_ofReal_lt_top
end Auto
