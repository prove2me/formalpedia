-- Prove2me | solution 1 for LateralTheory.KummerTheory.MVnatPf.map_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:32.20097+00:00
-- url     : https://prove2.me/submissions/7dfc59eb-cdfe-402e-9d5e-2c25081b54e0

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_33.hex_4e.Def_Development_EtaleCohomology_KummerTheory_MVnatPf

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.MVnatPf
open LateralTheory.KummerTheory.ContCut
namespace LateralTheory.KummerTheory.MVnatPf
theorem _root_.solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {A B : Scheme.{0}} (g : A ⟶ B) (x : Sec F B) :
    Sec.map φ (Sec.res g x) = Sec.res g (Sec.map φ x) := by
  show ((F.obj.map g.op) ≫ φ.hom.app (op A)).hom x = (φ.hom.app (op B) ≫ G.obj.map g.op).hom x
  rw [φ.hom.naturality]
end LateralTheory.KummerTheory.MVnatPf
