-- Prove2me | solution 1 for LateralTheory.E.t_D3Cut.goal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:14:43.207204+00:00
-- url     : https://prove2.me/submissions/9cf0a347-11bc-49f0-9e3b-bc570c628dbd

import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
import Definitions.hex_71.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_ValSuccAbove
import Theorems.hex_cc.hex_2c.Thm_LateralTheory_E_t_D3Cut_homD_of
import Theorems.hex_cc.hex_e2.Thm_LateralTheory_E_t_D3Cut_deltaCo_of
import Theorems.hex_66.hex_f5.Thm_LateralTheory_E_t_D3Cut_faces
import Theorems.hex_f7.hex_64.Thm_LateralTheory_E_t_D3Cut_goal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut
namespace LateralTheory.E.t_D3Cut
theorem _root_.solution : LateralTheory.E.EtaleChapterDThree := goal_of (deltaCo_of (homD_of faces))
end LateralTheory.E.t_D3Cut
