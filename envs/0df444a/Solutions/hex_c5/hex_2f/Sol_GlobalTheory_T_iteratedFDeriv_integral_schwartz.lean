-- Prove2me | solution 1 for GlobalTheory.T.iteratedFDeriv_integral_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:36:07.361317+00:00
-- url     : https://prove2.me/submissions/40330e88-9931-4907-856c-0c3cfe031047

import Mathlib
import Definitions.hex_96.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivIntegralSchwartz
import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_b4.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivIntegralSchwartzStatement
import Theorems.hex_d3.hex_0b.Thm_GlobalTheory_SchwInt_iteratedFDeriv_integral_eq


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
    ∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n (fun y => ∫ p, G p y ∂μ) x = ∫ p, iteratedFDeriv ℝ n (G p) x ∂μ := by
  first | exact @GlobalTheory.SchwInt.iteratedFDeriv_integral_eq | exact GlobalTheory.SchwInt.iteratedFDeriv_integral_eq | (intros; apply GlobalTheory.SchwInt.iteratedFDeriv_integral_eq <;> assumption)
end _root_.GlobalTheory.T
