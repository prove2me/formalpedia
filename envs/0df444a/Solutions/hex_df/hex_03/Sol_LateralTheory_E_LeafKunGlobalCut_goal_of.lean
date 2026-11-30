-- Prove2me | solution 1 for LateralTheory.E.LeafKunGlobalCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:12.981556+00:00
-- url     : https://prove2.me/submissions/10e91431-c9fd-4614-81e7-f9678edc7d4b

import Definitions.hex_bb.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunnethCut
import Definitions.hex_0f.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunGlobalCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.LeafKunnethCut
open LateralTheory LateralTheory.E LateralTheory.E.LeafKunGlobalCut
namespace LateralTheory.E.LeafKunGlobalCut
theorem _root_.solution (h1 : LeafKunFT) (h2 : LeafKunAffine) (h3 : LeafKunQcqs) : LateralTheory.E.LeafKunnethCut.LeafKunGlobal := by
  intro hB q _ k _ _ hq Y r _ _ S _ deg j b hb hSH X p _ _
  exact h3 hB q k hq r S deg j b (h2 hB q k hq r S deg j b (h1 hB q k hq r S deg j b hb hSH)) p
end LateralTheory.E.LeafKunGlobalCut
