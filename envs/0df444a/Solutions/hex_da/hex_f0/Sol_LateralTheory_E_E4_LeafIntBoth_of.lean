-- Prove2me | solution 1 for LateralTheory.E.E4.LeafIntBoth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:08.077521+00:00
-- url     : https://prove2.me/submissions/0ebbfdc4-c161-4349-9a02-3b22858cfba0

import Definitions.hex_31.hex_56.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfE
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
import Theorems.hex_fa.hex_1e.Thm_P2M_LateralTheory_E_E4_LeafIntBoth_of__318646178caf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution (hM : LeafMinpolyCoeff) : LeafIntBoth := LeafIntBoth_of' hM
end LateralTheory.E.E4
