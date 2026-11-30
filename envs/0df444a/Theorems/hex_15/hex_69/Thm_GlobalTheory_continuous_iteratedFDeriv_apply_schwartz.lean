-- Prove2me | Theorems.hex_15.hex_69.Thm_GlobalTheory_continuous_iteratedFDeriv_apply_schwartz
-- name    : GlobalTheory.continuous_iteratedFDeriv_apply_schwartz
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:38.150192+00:00
-- url     : https://prove2.me/theorems/1569b151-d98f-50de-9d1f-605397ce7bc1
-- title:
--   Global Theory: continuous iterated FDeriv apply schwartz
-- statement:
--   The Global Theory construction uses the continuous iterated FDeriv apply schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalVanishMul.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalVanishMul.lean#L12-L23

import Mathlib
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_23.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierModulatedSchwartzBoundsStatement
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSuperpositionStatement
import Definitions.hex_c9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegralStatement
import Definitions.hex_d2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommuteStatement
import Definitions.hex_8f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalVanishMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory

theorem GlobalTheory.continuous_iteratedFDeriv_apply_schwartz {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) (x : V) :
    Continuous (fun f : SchwartzMap V ℂ => iteratedFDeriv ℝ n f x) := by sorry
