-- Prove2me | Theorems.hex_2e.hex_88.Thm_P2M_GlobalTheory_FinitePlacesProbe_monotonicity__02284ba0f071
-- name    : P2M_GlobalTheory_FinitePlacesProbe_monotonicity__02284ba0f071
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:44.019058+00:00
-- url     : https://prove2.me/theorems/2e88b9ec-f6a3-57d5-8648-212d442a6a4d
-- title:
--   P2 M Global Theory Finite Places Probe monotonicity  02284ba0f071: P2 M Global Theory Finite Places Probe monotonicity  02284ba0f071
-- statement:
--   The P2 M Global Theory Finite Places Probe monotonicity  02284ba0f071 construction uses the P2 M Global Theory Finite Places Probe monotonicity  02284ba0f071 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SigmaMonoInConstant.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SigmaMonoInConstant.lean#L43-L50

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP
import Definitions.hex_ef.hex_6c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SigmaMonoInConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FinitePlacesProbe
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}

theorem P2M_GlobalTheory_FinitePlacesProbe_monotonicity__02284ba0f071 (O : FunData K Df) {C C' b : ℝ} (h0 : 0 ≤ C) (h : C ≤ C') (hb : 1 ≤ b) : O.bFP C b ≤ O.bFP C' b := by sorry

alias «GlobalTheory».«FinitePlacesProbe».«monotonicity₂» := P2M_GlobalTheory_FinitePlacesProbe_monotonicity__02284ba0f071
