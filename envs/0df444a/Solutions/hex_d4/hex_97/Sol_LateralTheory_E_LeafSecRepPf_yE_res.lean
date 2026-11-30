-- Prove2me | solution 1 for LateralTheory.E.LeafSecRepPf.yE_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:09:44.917193+00:00
-- url     : https://prove2.me/submissions/ce8cd984-188d-411a-8a9d-4c217a984027

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_c5.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafSecRepPf
import Theorems.hex_a2.hex_c6.Thm_LateralTheory_E_LeafSecRepPf_app_gen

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
theorem _root_.solution {G : Cᵒᵖ ⥤ ModuleCat.{1} R} {U U' : C} (a : U' ⟶ U) (η : (FP R).obj U ⟶ G) :
    yE R G U' ((FP R).map a ≫ η) = G.map a.op (yE R G U η) := by
  change η.app (op U') (((FP R).map a).app (op U') (gen R (𝟙 U'))) = _
  rw [app_gen, Category.id_comp]
  exact nat_gen R η a
end LateralTheory.E.LeafSecRepPf
