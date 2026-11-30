-- Prove2me | solution 1 for LateralTheory.E.LeafSecRepPf.yE_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:04:59.487605+00:00
-- url     : https://prove2.me/submissions/24dc472b-947b-484c-a670-180b0f724aa9

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_c5.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafSecRepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafSecRepPf
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf LateralTheory.E.LeafShIsoPf.Sh
universe u
variable {C : Type u} [Category.{0} C] (R : Type 1) [Ring R]
namespace LateralTheory.E.LeafSecRepPf
theorem _root_.solution {G : Cᵒᵖ ⥤ ModuleCat.{1} R} (U : C) (η η' : (FP R).obj U ⟶ G) :
    yE R G U (η - η') = yE R G U η - yE R G U η' := rfl
end LateralTheory.E.LeafSecRepPf
