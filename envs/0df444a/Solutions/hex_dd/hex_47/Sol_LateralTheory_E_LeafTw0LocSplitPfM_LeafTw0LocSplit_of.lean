-- Prove2me | solution 1 for LateralTheory.E.LeafTw0LocSplitPfM.LeafTw0LocSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:09:41.901453+00:00
-- url     : https://prove2.me/submissions/7ae02a4a-cef8-415c-b70d-298ee13a76a4

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
import Theorems.hex_e2.hex_42.Thm_LateralTheory_E_LeafTw0LocSplitPfM_LeafTw0GenFree_of
import Theorems.hex_06.hex_d5.Thm_LateralTheory_E_LeafTw0LocSplitPf_LeafTw0LocSplit_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocSplitPfM
namespace LateralTheory.E.LeafTw0LocSplitPfM
theorem _root_.solution (h1 : LateralTheory.E.LeafTw0LocSplitPf.LeafTw0LocGen) (h2 : LeafTw0TwFree) :
    LateralTheory.E.LeafTensMonoPf.LeafTw0LocSplit :=
  LateralTheory.E.LeafTw0LocSplitPf.LeafTw0LocSplit_of h1 (LeafTw0GenFree_of h2)
end LateralTheory.E.LeafTw0LocSplitPfM
