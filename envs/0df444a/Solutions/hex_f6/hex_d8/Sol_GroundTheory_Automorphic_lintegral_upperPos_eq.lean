-- Prove2me | solution 1 for GroundTheory.Automorphic.lintegral_upperPos_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:08.751445+00:00
-- url     : https://prove2.me/submissions/26b3a300-155d-455e-a1df-c3bfebf86569

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_c7.hex_f8.Thm_GroundTheory_Automorphic_measurable_diagUnipotentMul
import Theorems.hex_1d.hex_57.Thm_GroundTheory_Automorphic_exists_map_diagUnipotentMul_eq_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution (μA : Measure (diagPosSubgroup n 𝕜)) [μA.IsHaarMeasure]
    (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure]
    (μB : Measure (upperPosSubgroup n 𝕜)) [μB.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : upperPosSubgroup n 𝕜 → ℝ≥0∞, Measurable f →
      ∫⁻ b, f b ∂μB = c * ∫⁻ a, ∫⁻ u, f (diagUnipotentMul (a, u)) ∂μN ∂μA := by
  obtain ⟨c, hc, h⟩ := exists_map_diagUnipotentMul_eq_smul μA μN μB
  refine ⟨c⁻¹, inv_ne_zero hc, fun f hf => ?_⟩
  have hB : μB = c⁻¹ • map diagUnipotentMul (μA.prod μN) := by
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hB, lintegral_smul_measure, lintegral_map hf measurable_diagUnipotentMul,
    lintegral_prod (fun p => f (diagUnipotentMul p))
      (hf.comp measurable_diagUnipotentMul).aemeasurable, ENNReal.smul_def,
    smul_eq_mul]
end GroundTheory.Automorphic
