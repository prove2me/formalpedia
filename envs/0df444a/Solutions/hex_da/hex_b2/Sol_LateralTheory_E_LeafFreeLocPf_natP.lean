-- Prove2me | solution 1 for LateralTheory.E.LeafFreeLocPf.natP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:40.12913+00:00
-- url     : https://prove2.me/submissions/69e944be-8729-4474-9db4-f9e06752fed0

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_cb.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_LeafFreeLocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafFreeLocPf
namespace LateralTheory.E.LeafFreeLocPf
theorem _root_.solution (R : Type) [CommRing R] {X Y : PSh} (φ : X ⟶ Y) {V T : Scheme.{0}} (k : V ⟶ T)
    (z : ((freeP R).obj X).obj (op T)) :
    (((freeP R).map φ).app (op V)).hom ((((freeP R).obj X).map k.op).hom z) =
      (((freeP R).obj Y).map k.op).hom ((((freeP R).map φ).app (op T)).hom z) :=
  congrArg (fun m => m.hom z) (((freeP R).map φ).naturality k.op)
end LateralTheory.E.LeafFreeLocPf
