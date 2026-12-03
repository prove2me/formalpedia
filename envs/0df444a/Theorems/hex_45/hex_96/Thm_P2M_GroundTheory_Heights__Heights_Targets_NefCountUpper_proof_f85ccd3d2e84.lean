-- Prove2me | Theorems.hex_45.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountUpper_proof_f85ccd3d2e84
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NefCountUpper_proof_f85ccd3d2e84
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:44:50.759252+00:00
-- url     : https://prove2.me/theorems/45961514-ecd4-5a43-b784-3f6f4c832cd3
-- title:
--   P2 M Ground Theory Heights  Heights Targets Nef Count Upper proof f85ccd3d2e84: P2 M Ground Theory Heights  Heights Targets Nef Count Upper proof f85ccd3d2e84
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Nef Count Upper proof f85ccd3d2e84 construction uses the P2 M Ground Theory Heights  Heights Targets Nef Count Upper proof f85ccd3d2e84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountUpper.lean#L15-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountUpper.lean#L15-L105

import Mathlib
import Definitions.hex_20.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpper
import Definitions.hex_c0.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefSmallApprox
import Definitions.hex_9b.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpperCurve
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
import Definitions.hex_e9.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountUpper
import Theorems.hex_5f.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_proof_a5e476ddade5
import Theorems.hex_cb.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_proof_d32982fffe6d
import Theorems.hex_b9.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G4_proof_45e4e3e1c269
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_91.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_proof_02c01d2f651c
import Theorems.hex_95.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_proof_a77085229267

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Targets_NefCountUpper_proof_f85ccd3d2e84 (hApx : NefSmallApprox.Statement) (hCurve : NefCountUpperCurve.Statement)
    (h7 : G7.Statement) (hPack : PackingStatement) : NefCountUpper.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NefCountUpper».«proof» := P2M_GroundTheory_Heights__Heights_Targets_NefCountUpper_proof_f85ccd3d2e84
