-- Prove2me | Theorems.hex_09.hex_e9.Thm_GlobalTheory_SiegQ_norm_qv_lt
-- name    : GlobalTheory.SiegQ.norm_qv_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:37:36.000578+00:00
-- url     : https://prove2.me/theorems/09e94919-825e-43eb-b354-1339ce9e07cb
-- title:
--   Sieg Q: norm qv lt
-- statement:
--   The Sieg Q construction uses the norm qv lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitQExpansionCoeffsIntegral.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitQExpansionCoeffsIntegral.lean#L22-L31

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter

theorem GlobalTheory.SiegQ.norm_qv_lt {M : ℕ} (hM : 0 < M) (τ : ℍ) : ‖_root_.GlobalTheory.SiegQ.qv M τ‖ < 1 := by sorry
