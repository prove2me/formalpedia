-- Prove2me | solution 1 for LateralTheory.E.LeafLinePf.sec_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:47:03.135684+00:00
-- url     : https://prove2.me/submissions/592c852e-6777-4d70-a780-968e869f5fb9

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf
namespace LateralTheory.E.LeafLinePf
theorem _root_.solution : sec ≫ PGL.pr 1 = 𝟙 (ofCat (glCat 1)) := rfl
end LateralTheory.E.LeafLinePf
