-- Prove2me | solution 1 for GlobalTheory.PinchBasis.app_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:21:20.984992+00:00
-- url     : https://prove2.me/submissions/e5259077-9845-47a7-981a-b907f6845b50

import Mathlib
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackAppOfIsBasisOpens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PinchBasis
namespace GlobalTheory.PinchBasis
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) {W V : Y.Opens} (i : W ⟶ V) (s : Γ(Y, V)) :
    (f.app W).hom ((Y.presheaf.map i.op).hom s) =
      (X.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op).hom ((f.app V).hom s) :=
  congrArg (fun φ => φ.hom s) (f.naturality i.op)
end GlobalTheory.PinchBasis
