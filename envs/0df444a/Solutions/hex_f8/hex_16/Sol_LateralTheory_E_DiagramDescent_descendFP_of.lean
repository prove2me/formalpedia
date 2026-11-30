-- Prove2me | solution 1 for LateralTheory.E.DiagramDescent.descendFP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:19:39.136948+00:00
-- url     : https://prove2.me/submissions/551eb068-4b8a-425b-9a8c-d6675a812d6c

import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Definitions.hex_45.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendMapPf
import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
import Definitions.hex_d8.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_DgMapIsPullback
import Definitions.hex_f2.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairRelPf
import Definitions.hex_6a.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTripleFPPf
import Definitions.hex_94.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_DiagramDescent
import Theorems.hex_f5.hex_b4.Thm_LateralTheory_E_LeafDescendFPPf_diagramDescent_of_objects_pairs_triples
import Theorems.hex_84.hex_09.Thm_LateralTheory_E_LeafInclDescendPf_LeafInclDescend_of
import Theorems.hex_0f.hex_c0.Thm_LateralTheory_E_LeafMapFPPf2_morphismDescent_of_isLimit
import Theorems.hex_b0.hex_bc.Thm_LateralTheory_E_LeafMapFPPf_morphismDescent_of_isLimit
import Theorems.hex_16.hex_ae.Thm_LateralTheory_E_LeafObjFPPf_objectDescent_of_affineDescent
import Theorems.hex_93.hex_6e.Thm_LateralTheory_E_LeafObjGluePf_LeafObjGlue_of
import Theorems.hex_ec.hex_1e.Thm_LateralTheory_E_LeafPairFPPf_pairDescent_of_objects_morphisms
import Theorems.hex_9a.hex_c3.Thm_LateralTheory_E_LeafPairRelPf_LeafPairRel_of
import Theorems.hex_2d.hex_88.Thm_LateralTheory_E_LeafTripleFPPf_tripleDescent_of_pairRelation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafDescendFPPf
open LateralTheory LateralTheory.E LateralTheory.E.DiagramDescent
namespace LateralTheory.E.DiagramDescent
theorem _root_.solution (hA : LateralTheory.E.LeafObjFPPf.LeafObjAff) (hG : LateralTheory.E.LeafObjGluePf.LeafGlueTwo)
    (hQ : LateralTheory.E.LeafObjFPPf.LeafQCQSInduct) (hI : LateralTheory.E.LeafInclDescendPf.LeafInclPiece)
    (hL : LateralTheory.E.LeafMapFPPf.LeafLimFP) (hF : LateralTheory.E.LeafPairRelPf.LeafFactorStage) : LeafDescendFP := by
  have hO : LeafObjFP := LateralTheory.E.LeafObjFPPf.objectDescent_of_affineDescent hA
    (LateralTheory.E.LeafObjGluePf.LeafObjGlue_of (LateralTheory.E.LeafInclDescendPf.LeafInclDescend_of hI) hG) hQ
  exact diagramDescent_of_objects_pairs_triples hO (LateralTheory.E.LeafPairFPPf.pairDescent_of_objects_morphisms hO (LateralTheory.E.LeafMapFPPf2.morphismDescent_of_isLimit hL))
    (LateralTheory.E.LeafTripleFPPf.tripleDescent_of_pairRelation (LateralTheory.E.LeafPairRelPf.LeafPairRel_of hO hF))
end LateralTheory.E.DiagramDescent
