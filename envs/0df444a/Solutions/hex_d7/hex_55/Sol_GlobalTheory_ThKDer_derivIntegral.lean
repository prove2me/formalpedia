-- Prove2me | solution 1 for GlobalTheory.ThKDer.derivIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:17:05.005398+00:00
-- url     : https://prove2.me/submissions/639ee813-0d0a-45ca-8de1-7f01b5d6d469

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_75.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieDerivativePolynomialFockSeesawStatement
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_0a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineActionDerivativePureTensorStatement
import Definitions.hex_de.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamilyStatement
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralSmoothAlongRealLines
import Theorems.hex_ca.hex_4c.Thm_GlobalTheory_T_has_deriv_at_integral_dominated_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThKDer
namespace GlobalTheory.ThKDer
theorem _root_.solution : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (F F₁ F₂ : ℝ → α → ℂ) (B : ℝ),
    (∀ x s, HasDerivAt (fun r => F r x) (F₁ s x) s) → (∀ x s, HasDerivAt (fun r => F₁ r x) (F₂ s x) s) →
    (∀ s, Integrable (F s) μ) → (∀ s, Integrable (F₁ s) μ) → (∀ s, Integrable (F₂ s) μ) →
    (∀ s ∈ Set.Icc (-1 : ℝ) 1, ∫ x, ‖F₁ s x‖ ∂μ ≤ B) → (∀ s ∈ Set.Icc (-1 : ℝ) 1, ∫ x, ‖F₂ s x‖ ∂μ ≤ B) →
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, F₁ 0 x ∂μ) 0 := GlobalTheory.T.has_deriv_at_integral_dominated_family
end GlobalTheory.ThKDer
