-- Prove2me | solution 1 for LateralTheory.KummerTheory.FlasquePf.freeGen_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:37.873161+00:00
-- url     : https://prove2.me/submissions/4fed45b4-d689-491d-8c06-81f8d62e0947

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FlasquePf
variable {R : Type} [CommRing R]
namespace LateralTheory.KummerTheory.FlasquePf
theorem _root_.solution (P : PSh) {V U : Scheme.{0}} (h : V ⟶ U) (x : P.obj (op U)) :
    Sec.res h (freeGen R P U x) = freeGen R P V (P.map h.op x) := by
  unfold freeGen Sec.res
  change ((toSheafify Scheme.etaleTopology ((freeP R).obj P)).app (op U) ≫
    (sheafify Scheme.etaleTopology ((freeP R).obj P)).map h.op).hom (ModuleCat.freeMk (ULift.up x)) = _
  rw [← NatTrans.naturality]
  change ((toSheafify Scheme.etaleTopology ((freeP R).obj P)).app (op V)).hom
    ((ModuleCat.free _).map _ (ModuleCat.freeMk _)) = _
  exact congrArg (fun y => ((toSheafify Scheme.etaleTopology ((freeP R).obj P)).app (op V)).hom y)
    (ModuleCat.free_map_apply _ _)
end LateralTheory.KummerTheory.FlasquePf
