-- Prove2me | solution 1 for LateralTheory.E.E4.LeafUnitsFG_of_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:02:00.931566+00:00
-- url     : https://prove2.me/submissions/dfde9c6b-3991-4400-b749-ba6bdda33753

import Definitions.hex_ac.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfB
import Definitions.hex_b6.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfC
import Theorems.hex_0b.hex_d9.Thm_LateralTheory_E_E4_LeafNoetherCurve_of
import Theorems.hex_c5.hex_d2.Thm_LateralTheory_E_E4_LeafUnitsFG_of_leaves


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
theorem _root_.solution (hD : LeafNoetherDim) (hV : LeafOrdAtInfinity) : LeafUnitsFG :=
  LeafUnitsFG_of_leaves (LeafNoetherCurve_of hD) hV
end LateralTheory.E.E4
