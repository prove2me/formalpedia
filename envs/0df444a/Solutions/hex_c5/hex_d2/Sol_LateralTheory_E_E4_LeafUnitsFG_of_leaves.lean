-- Prove2me | solution 1 for LateralTheory.E.E4.LeafUnitsFG_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:15.693843+00:00
-- url     : https://prove2.me/submissions/8ad02641-2de5-4425-b2d3-44a784403176

import Definitions.hex_4a.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfA
import Definitions.hex_ac.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfB
import Theorems.hex_7d.hex_13.Thm_LateralTheory_E_E4_LeafUnitsFG_of_curve
import Theorems.hex_22.hex_9d.Thm_LateralTheory_E_E4_LeafUnitsOrdCurve_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
namespace LateralTheory.E.E4
theorem _root_.solution (hN : LeafNoetherCurve) (hV : LeafOrdAtInfinity) : LeafUnitsFG :=
  LeafUnitsFG_of_curve (LeafUnitsOrdCurve_of hN hV)
end LateralTheory.E.E4
