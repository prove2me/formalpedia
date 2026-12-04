-- Prove2me | Theorems.hex_25.hex_80.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_conjF_star__44759e2b5638
-- name    : P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_conjF_star__44759e2b5638
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:16.901692+00:00
-- url     : https://prove2.me/theorems/2580ad55-46b2-5d00-88dc-3184f0f26828
-- title:
--   P2 M Formalism L2 SG NGCut Normal Vector Pairings conj F star  44759e2b5638: P2 M Formalism L2 SG NGCut Normal Vector Pairings conj F star  44759e2b5638
-- statement:
--   The P2 M Formalism L2 SG NGCut Normal Vector Pairings conj F star  44759e2b5638 construction uses the P2 M Formalism L2 SG NGCut Normal Vector Pairings conj F star  44759e2b5638 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadingMinorEqPointMinor.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadingMinorEqPointMinor.lean#L29-L30

import Mathlib
import Definitions.hex_ee.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCOfOcc
import Definitions.hex_6d.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GflagSwap
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_79.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorEqPointMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_conjF_star__44759e2b5638 {D : D7} (x : D.host.E) : D.conjF x = star x := by sorry

alias «Formalism».«L2».«SG».«NGCut».«NormalVectorPairings».«conjF_star'» := P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_conjF_star__44759e2b5638
