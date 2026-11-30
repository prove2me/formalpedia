-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.res_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:55.322193+00:00
-- url     : https://prove2.me/submissions/6007f1a6-1dd3-4c9e-aba4-892ea0910a85

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution {R : Type} [CommRing R] (hE : LeafEv) {G : Shv R} {X : Scheme.{0}} {U : X.Opens}
    (m : (free R).obj (Qp U) ⟶ G) :
    Sec.res U.ι (ev ((free R).map (pushout.inl _ _) ≫ m)) = Sec.res U.ι (ev ((free R).map (pushout.inr _ _) ≫ m)) := by
  rw [← (hE R G X).2.2, ← (hE R G X).2.2, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    pushout.condition]
end LateralTheory.CohomologicalPurity.DictPf
