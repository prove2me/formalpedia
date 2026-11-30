-- Prove2me | solution 1 for LateralTheory.E.LeafSSCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:40:11.179161+00:00
-- url     : https://prove2.me/submissions/d271d250-e1af-432b-b50a-d7a41f67bd1f

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSSCut
namespace LateralTheory.E.LeafSSCut
theorem _root_.solution (h1 : LeafFilt) (h2 : LeafCompare) (h3 : LeafTerms) : E4.LeafSS := by
  intro hy R _ F Y X f _ n hE hfin
  refine h2 hy R F f n hE ?_
  refine h1 hy R ((chains R).obj (cech f)) F n ?_
  intro r hr hrn
  exact h3 hy R F f r (n - r) (fun Z g hg => hfin Z g hg (n - r) (by omega))
end LateralTheory.E.LeafSSCut
