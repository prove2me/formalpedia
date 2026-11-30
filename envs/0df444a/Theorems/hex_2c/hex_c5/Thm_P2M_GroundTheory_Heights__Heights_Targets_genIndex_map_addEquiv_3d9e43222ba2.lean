-- Prove2me | Theorems.hex_2c.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Targets_genIndex_map_addEquiv_3d9e43222ba2
-- name    : P2M_GroundTheory_Heights__Heights_Targets_genIndex_map_addEquiv_3d9e43222ba2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:38.425701+00:00
-- url     : https://prove2.me/theorems/2cc540d9-c520-5b46-870a-5a055cd7ee67
-- title:
--   P2 M Ground Theory Heights  Heights Targets gen Index map add Equiv 3d9e43222ba2: P2 M Ground Theory Heights  Heights Targets gen Index map add Equiv 3d9e43222ba2
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets gen Index map add Equiv 3d9e43222ba2 construction uses the P2 M Ground Theory Heights  Heights Targets gen Index map add Equiv 3d9e43222ba2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxLattice.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxLattice.lean#L46-L50

import Mathlib
import Definitions.hex_a1.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxLattice
import Definitions.hex_9c.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFieldNumber
import Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
import Definitions.hex_95.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartLatFull
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_99.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveBoxLattice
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.Inter

theorem P2M_GroundTheory_Heights__Heights_Targets_genIndex_map_addEquiv_3d9e43222ba2 {G : Type*} [AddCommGroup G] (m : G ≃+ G) (A B : AddSubgroup G) :
    genIndex (A.map m.toAddMonoidHom) (B.map m.toAddMonoidHom) = genIndex A B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«genIndex_map_addEquiv» := P2M_GroundTheory_Heights__Heights_Targets_genIndex_map_addEquiv_3d9e43222ba2
