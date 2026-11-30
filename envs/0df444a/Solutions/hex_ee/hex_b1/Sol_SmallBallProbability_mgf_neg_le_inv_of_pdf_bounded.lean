-- Prove2me | solution 1 for SmallBallProbability.mgf_neg_le_inv_of_pdf_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:09.403978+00:00
-- url     : https://prove2.me/submissions/e2d2690d-5902-4c19-b0c1-3c6626ead3f9

import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Definitions.hex_7d.hex_dc.Def_SLT_SmallBallProb
import Theorems.hex_72.hex_36.Thm_SmallBallProbability_integral_exp_neg_mul_le_inv_of_dens_le_one_ae

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
open SmallBallProbability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace SmallBallProbability
theorem _root_.solution
    {X : Ω → ℝ} [IsProbabilityMeasure μ] (hX : Measurable X)
    [hpdf : HasPDF X μ volume]
    (hX_nn : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hpdf_le : ∀ᵐ x ∂volume, pdf X μ volume x ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    mgf X μ (-t) ≤ 1 / t := by
  unfold mgf
  -- Use the law of the unconscious statistician
  have h_eq : ∫ ω, exp ((-t) * X ω) ∂μ = ∫ x, (pdf X μ volume x).toReal * exp ((-t) * x) := by
    have hf_aesm : AEStronglyMeasurable (fun x : ℝ => exp ((-t) * x)) volume :=
      (measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    have h := @pdf.integral_pdf_smul _ _ _ _ μ volume _ _ _ _ X hpdf (fun x => exp ((-t) * x)) hf_aesm
    simp only [smul_eq_mul] at h
    exact h.symm
  rw [h_eq]
  -- The pdf is bounded by 1 a.e. (from hypothesis) and supported on [0, ∞) a.e. (since X ≥ 0 a.e.)
  have hf_supp : ∀ᵐ x ∂volume, x < 0 → pdf X μ volume x = 0 := by
    -- X ≥ 0 a.e. means the pushforward measure is supported on [0, ∞)
    -- So pdf is 0 a.e. on (-∞, 0)
    have h_map : μ.map X (Iio 0) = 0 := by
      rw [Measure.map_apply hX measurableSet_Iio]
      have h_subset : X ⁻¹' Iio 0 ⊆ {ω | ¬(0 ≤ X ω)} := fun ω hω => not_le.mpr (Set.mem_preimage.mp hω)
      exact measure_mono_null h_subset (ae_iff.mp hX_nn)
    -- Use that pdf integrates to the pushforward measure
    have h_integral : ∫⁻ x in Iio 0, pdf X μ volume x ∂volume ≤ μ.map X (Iio 0) :=
      setLIntegral_pdf_le_map X μ volume (Iio 0)
    have h_integral_zero : ∫⁻ x in Iio 0, pdf X μ volume x ∂volume = 0 := by
      refine le_antisymm ?_ bot_le
      simpa [h_map] using h_integral
    -- Since pdf is non-negative and integral is 0, pdf is 0 a.e.
    have h_ae_zero : ∀ᵐ x ∂volume, x ∈ Iio 0 → pdf X μ volume x = 0 :=
      (setLIntegral_eq_zero_iff measurableSet_Iio (measurable_pdf X μ volume)).mp h_integral_zero
    filter_upwards [h_ae_zero] with x hx hx_neg
    exact hx (Set.mem_Iio.mpr hx_neg)
  calc ∫ x, (pdf X μ volume x).toReal * exp ((-t) * x)
      = ∫ x, (pdf X μ volume x).toReal * exp (-t * x) := by ring_nf
    _ ≤ 1 / t := integral_exp_neg_mul_le_inv_of_dens_le_one_ae
        (measurable_pdf X μ volume) hpdf_le hf_supp t ht
end SmallBallProbability
