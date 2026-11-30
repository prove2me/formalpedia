-- Prove2me | Theorems.hex_32.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Targets_linEval_single_last_358238134de1
-- name    : P2M_GroundTheory_Heights__Heights_Targets_linEval_single_last_358238134de1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T04:41:05.457811+00:00
-- url     : https://prove2.me/theorems/320ca5a3-fa9e-41c9-b5dd-4d1cdfd993b3
-- title:
--   P2 M Ground Theory Heights  Heights Targets lin Eval single last 358238134de1: P2 M Ground Theory Heights  Heights Targets lin Eval single last 358238134de1
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets lin Eval single last 358238134de1 construction uses the P2 M Ground Theory Heights  Heights Targets lin Eval single last 358238134de1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLelongPolyLimit.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLelongPolyLimit.lean#L26-L28

import Mathlib
import Definitions.hex_de.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StLelongPolyLimit
import Definitions.hex_45.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StVarIntGraph
import Definitions.hex_2e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StLocalMultComap
import Definitions.hex_20.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StLelongWeightLimit
import Definitions.hex_c0.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLelongPolyLimit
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

theorem P2M_GroundTheory_Heights__Heights_Targets_linEval_single_last_358238134de1 {n : ℕ} (x : Fin (n + 1) → ℂ) :
    linEval (Pi.single (Fin.last n) 1) x = x (Fin.last n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«linEval_single_last» := P2M_GroundTheory_Heights__Heights_Targets_linEval_single_last_358238134de1
