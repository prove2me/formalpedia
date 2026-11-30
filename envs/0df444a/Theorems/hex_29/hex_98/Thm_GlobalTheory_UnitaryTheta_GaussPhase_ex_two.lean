-- Prove2me | Theorems.hex_29.hex_98.Thm_GlobalTheory_UnitaryTheta_GaussPhase_ex_two
-- name    : GlobalTheory.UnitaryTheta.GaussPhase.ex_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:16:51.305667+00:00
-- url     : https://prove2.me/theorems/2998e6a5-6e7b-5031-b88b-586dc24ffa19
-- title:
--   Gauss Phase: ex two
-- statement:
--   The Gauss Phase construction uses the ex two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryFiniteGaussSumPhaseRootOfUnity.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryFiniteGaussSumPhaseRootOfUnity.lean#L31-L32

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsZeroOrPosMulRootOfUnityFiniteGaussSum
import Definitions.hex_72.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryFiniteGaussSumPhaseRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.UnitaryTheta GlobalTheory.UnitaryTheta.GaussPhase

theorem GlobalTheory.UnitaryTheta.GaussPhase.ex_two (m : ℤ) : ex (2 * m) = 1 := by sorry
