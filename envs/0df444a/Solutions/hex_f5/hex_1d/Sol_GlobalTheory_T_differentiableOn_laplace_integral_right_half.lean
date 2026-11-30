-- Prove2me | solution 1 for GlobalTheory.T.differentiableOn_laplace_integral_right_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:22:29.959108+00:00
-- url     : https://prove2.me/submissions/5c5770f3-67cc-427b-a6c1-ec9a7accaec2

import Mathlib
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalf
import Mathlib
import Definitions.hex_eb.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalfStatement
import Theorems.hex_e7.hex_cc.Thm_GlobalTheory_CompanionTheory_HoloFamily_differentiableOn_integral_mul_cexp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (G : X → ℂ) (L : X → ℝ), AEStronglyMeasurable G μ → Measurable L → (∀ σ : ℝ, 0 < σ → Integrable (fun x => ‖G x‖ * Real.exp (σ * L x)) μ) → DifferentiableOn ℂ (fun u : ℂ => ∫ x, G x * Complex.exp (u * (L x : ℂ)) ∂μ) {u : ℂ | 0 < u.re} := by
  first | exact @GlobalTheory.CompanionTheory.HoloFamily.differentiableOn_integral_mul_cexp | exact GlobalTheory.CompanionTheory.HoloFamily.differentiableOn_integral_mul_cexp | (intros; apply GlobalTheory.CompanionTheory.HoloFamily.differentiableOn_integral_mul_cexp <;> assumption)
end _root_.GlobalTheory.T
