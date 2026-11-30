-- Prove2me | Theorems.hex_37.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_LelongLimitGoodPoints_proof_51f69a1f7f0d
-- name    : P2M_GroundTheory_Heights__Heights_LelongLimitGoodPoints_proof_51f69a1f7f0d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T13:30:10.647589+00:00
-- url     : https://prove2.me/theorems/374dc53e-cb53-418e-afbc-cce27e56392b
-- title:
--   P2 M Ground Theory Heights  Heights Lelong Limit Good Points proof 51f69a1f7f0d: P2 M Ground Theory Heights  Heights Lelong Limit Good Points proof 51f69a1f7f0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Lelong Limit Good Points proof 51f69a1f7f0d construction uses the P2 M Ground Theory Heights  Heights Lelong Limit Good Points proof 51f69a1f7f0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLelongLimitGoodPoints.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLelongLimitGoodPoints.lean#L13-L48

import Mathlib
import Definitions.hex_24.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLelongLimitGoodPoints
import Definitions.hex_1c.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDivisorGeneralPointBranches
import Definitions.hex_67.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLelongLimitAtBranches
import Definitions.hex_40.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLelongLimit
import Definitions.hex_f5.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLelongLimitGoodPoints
import Theorems.hex_da.hex_18.Thm_P2M_GroundTheory_Heights__Heights_LelongLimit_proof_0051504eefea

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff

theorem P2M_GroundTheory_Heights__Heights_LelongLimitGoodPoints_proof_51f69a1f7f0d (hBr : DivisorGeneralPointBranches.Statement)
    (hLim : LelongLimitAtBranches.Statement) (hOrd : LocalOrder.Statement) :
    LelongLimitGoodPoints.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LelongLimitGoodPoints».«proof» := P2M_GroundTheory_Heights__Heights_LelongLimitGoodPoints_proof_51f69a1f7f0d
