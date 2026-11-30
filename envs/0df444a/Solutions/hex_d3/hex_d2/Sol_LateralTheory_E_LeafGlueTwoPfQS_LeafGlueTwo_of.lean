-- Prove2me | solution 1 for LateralTheory.E.LeafGlueTwoPfQS.LeafGlueTwo_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:18:21.35841+00:00
-- url     : https://prove2.me/submissions/b33bd987-6b76-4f77-90a7-4361172b2bfa

import Definitions.hex_2c.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfFP
import Definitions.hex_1e.hex_dc.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfQS
import Theorems.hex_90.hex_f3.Thm_LateralTheory_E_LeafGlueTwoPfQS_leafPushoutQS
import Theorems.hex_a4.hex_7e.Thm_P2M_LateralTheory_E_LeafGlueTwoPfFP_LeafGlueTwo_of__4b2af929d63e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology GlobalTheory.GlueModels LateralTheory.E.LeafGlueTwoPfFP
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueTwoPfQS
namespace LateralTheory.E.LeafGlueTwoPfQS
theorem _root_.solution : LateralTheory.E.LeafObjGluePf.LeafGlueTwo :=
  LateralTheory.E.LeafGlueTwoPfFP.LeafGlueTwo_of' leafPushoutQS
end LateralTheory.E.LeafGlueTwoPfQS
