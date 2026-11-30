-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ThomClassRestriction.LeafTau_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:13.209528+00:00
-- url     : https://prove2.me/submissions/b29197ef-fc46-4a21-8d3e-b925814c294b

import Definitions.hex_5e.hex_fd.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauResPf
import Definitions.hex_97.hex_3a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauOf
import Theorems.hex_28.hex_da.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTau_ofU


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ThomClassRestriction
namespace LateralTheory.CohomologicalPurity.Thom.ThomClassRestriction
theorem _root_.solution (hBd : LeafBd) (hG : LeafGeo) (hPB : LeafPB) (hTl : LeafTail)
    (hU : LeafTauU) (hT : LeafTauTop) : LeafTau :=
  LeafTau_ofU hBd hG hPB hTl hU hT
end LateralTheory.CohomologicalPurity.Thom.ThomClassRestriction
