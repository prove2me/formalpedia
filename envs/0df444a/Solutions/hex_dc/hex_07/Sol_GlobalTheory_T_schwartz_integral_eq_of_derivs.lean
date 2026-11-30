-- Prove2me | solution 1 for GlobalTheory.T.schwartz_integral_eq_of_derivs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:46.267408+00:00
-- url     : https://prove2.me/submissions/d26d51a8-9ff9-4e02-8743-331c7a2df2bf

import Mathlib
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivsStatement
import Theorems.hex_91.hex_da.Thm_GlobalTheory_SchwClm_clm_integral_eq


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
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Type} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    (G : P → SchwartzMap V ℂ), Continuous G → ∀ (C : Set P), IsCompact C → (∀ p ∉ C, G p = 0) →
    ∀ (S : SchwartzMap V ℂ), (∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n S x = ∫ p, iteratedFDeriv ℝ n (G p) x ∂μ) →
    ∀ (l : SchwartzMap V ℂ →L[ℂ] ℂ), l S = ∫ p, l (G p) ∂μ := by
  first | exact @GlobalTheory.SchwClm.clm_integral_eq | exact GlobalTheory.SchwClm.clm_integral_eq | (intros; apply GlobalTheory.SchwClm.clm_integral_eq <;> assumption)
end _root_.GlobalTheory.T
