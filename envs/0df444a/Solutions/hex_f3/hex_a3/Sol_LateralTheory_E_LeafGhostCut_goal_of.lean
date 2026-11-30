-- Prove2me | solution 1 for LateralTheory.E.LeafGhostCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:51.206199+00:00
-- url     : https://prove2.me/submissions/9b6f3307-a035-439c-ae42-604ed1bf4957

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Theorems.hex_7a.hex_f9.Thm_LateralTheory_E_LeafGhostCut_relExact
import Theorems.hex_47.hex_b3.Thm_LateralTheory_E_LeafGhostCut_relNat
import Theorems.hex_6f.hex_ce.Thm_LateralTheory_E_LeafGhostCut_goal_of_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafGhostCut
open LateralTheory.E.E4
namespace LateralTheory.E.LeafGhostCut
theorem _root_.solution (hCore : LeafGhostRel) : LateralTheory.E.E4.LeafGhost := goal_of_all relExact relNat hCore
end LateralTheory.E.LeafGhostCut
