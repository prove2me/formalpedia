-- Prove2me | Theorems.hex_0f.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Targets_LelongPolyLimit_of_mult_weight_84a9c4990548
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LelongPolyLimit_of_mult_weight_84a9c4990548
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:31:54.811067+00:00
-- url     : https://prove2.me/theorems/0f194125-547c-592d-a8d2-b81791559d38
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lelong Poly Limit of mult weight 84a9c4990548: P2 M Ground Theory Heights  Heights Targets Lelong Poly Limit of mult weight 84a9c4990548
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lelong Poly Limit of mult weight 84a9c4990548 construction uses the P2 M Ground Theory Heights  Heights Targets Lelong Poly Limit of mult weight 84a9c4990548 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PVarIntGraphX.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PVarIntGraphX.lean#L100-L102

import Mathlib
import Definitions.hex_22.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StVarIntGraphCompact
import Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
import Definitions.hex_c0.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLelongPolyLimit
import Definitions.hex_5a.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PIntegralIndep
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_e6.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVarIntGraphX
import Theorems.hex_84.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_linForm_single_50b347f8c25b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Filter Topology Matrix
open scoped ContDiff
open GroundTheory.Heights₂.Heights (varInt SmoothNear localMult linEval linForm linForm_single)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet)

theorem P2M_GroundTheory_Heights__Heights_Targets_LelongPolyLimit_of_mult_weight_84a9c4990548 (hMult : LocalMultComap.Statement) (hWeight : LelongWeightLimit.Statement) :
    LelongPolyLimit.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LelongPolyLimit».«of_mult_weight» := P2M_GroundTheory_Heights__Heights_Targets_LelongPolyLimit_of_mult_weight_84a9c4990548
