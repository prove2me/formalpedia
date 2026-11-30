-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.hasFDerivAt_integral_schwartz_bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:34:35.891241+00:00
-- url     : https://prove2.me/submissions/8d383c7b-1503-49a8-be42-44cfd0da161c

import Mathlib
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin
import Theorems.hex_21.hex_78.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_infty_ne_zero
import Theorems.hex_58.hex_6f.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_contDiff_bil
import Theorems.hex_dc.hex_b8.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_continuous_fderiv_bil_left
import Theorems.hex_a2.hex_21.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_exists_bound_bilD
import Theorems.hex_5d.hex_02.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_integrable_schwartz_bilin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
noncomputable section
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable (Ψ : 𝓢(V, ℂ)) (B : V →L[ℝ] X →L[ℝ] V) {U : Set X} (hU : IsOpen U) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x ∈ U, ∀ v, c * ‖v‖ ≤ ‖B v x‖)
    {κ : α → ℂ} {w : α → V} (hκ : AEStronglyMeasurable κ μ) (hw : AEStronglyMeasurable w μ)
    {k : ℕ} (hint : Integrable (fun a => ‖κ a‖ * ((1 + ‖w a‖) ^ k)⁻¹) μ)
include hU hc hB hκ hw hint
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
theorem _root_.solution {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun x => ∫ a, κ a * Ψ (B (w a) x) ∂μ)
      (∫ a, κ a • fderiv ℝ (fun x => Ψ (B (w a) x)) x ∂μ) x := by
  obtain ⟨C, -, hC⟩ := exists_bound_bilD Ψ B hc hB 1 k
  have hbd : ∀ y ∈ U, ∀ a, ‖κ a • fderiv ℝ (fun x => Ψ (B (w a) x)) y‖ ≤
      C * (‖κ a‖ * ((1 + ‖w a‖) ^ k)⁻¹) := by
    intro y hy a
    have h := hC y hy (w a)
    rw [bilD, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h
    rw [norm_smul]
    calc ‖κ a‖ * ‖fderiv ℝ (fun x => Ψ (B (w a) x)) y‖ ≤ ‖κ a‖ * (C * ((1 + ‖w a‖) ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = C * (‖κ a‖ * ((1 + ‖w a‖) ^ k)⁻¹) := by ring
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x a => κ a * Ψ (B (w a) x))
    (F' := fun x a => κ a • fderiv ℝ (fun x => Ψ (B (w a) x)) x) (hU.mem_nhds hx) ?_
    (integrable_schwartz_bilin Ψ B hc hB hκ hw hint hx) ?_ ?_ (hint.const_mul C) ?_
  · exact Filter.Eventually.of_forall fun y =>
      hκ.mul ((Ψ.continuous.comp (B.continuous.clm_apply continuous_const)).comp_aestronglyMeasurable hw)
  · exact hκ.smul ((continuous_fderiv_bil_left Ψ B x).comp_aestronglyMeasurable hw)
  · exact ae_of_all _ fun a y hy => hbd y hy a
  · refine ae_of_all _ fun a y _ => ?_
    exact (((contDiff_bil Ψ B (w a)).differentiable infty_ne_zero) y).hasFDerivAt.const_mul (κ a)
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
