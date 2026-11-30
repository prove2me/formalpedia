-- Prove2me | solution 1 for LateralTheory.E.LeafTwSecPf.LeafTwSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:57.124196+00:00
-- url     : https://prove2.me/submissions/b579c5c2-dc43-4233-94f3-233a6776b8c6

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwSecPf
namespace LateralTheory.E.LeafTwSecPf
theorem _root_.solution (h : LeafTwLB) : LateralTheory.E.LeafTwistPf.LeafTwSec := by
  intro q _ B _ ζ i j
  let K := (Over.forget (Spec (CommRingCat.of B))).pushforwardContinuousSheafificationCompatibility
    (ModuleCat.{1} (ULift.{1} (ZMod q))) (Scheme.etaleTopology.over (Spec (CommRingCat.of B))) Scheme.etaleTopology
  haveI := h q B ζ i
  haveI := h q B ζ j
  let Φ := (K.app (Scheme.Γ ⋙ twF q i)).symm ≪≫ (asIso ((presheafToSheaf _ _).map (cmap ζ i))).symm ≪≫
    asIso ((presheafToSheaf _ _).map (cmap ζ j)) ≪≫ K.app (Scheme.Γ ⋙ twF q j)
  let Ψ := (sheafToPresheaf _ _).mapIso Φ
  refine ⟨fun U x => (Ψ.app (op (Over.mk x))).toLinearEquiv, ?_⟩
  intro V U g x s
  have := congrArg (fun f => f.hom s) (Ψ.hom.naturality (Over.homMk g : Over.mk (g ≫ x) ⟶ Over.mk x).op)
  exact this
end LateralTheory.E.LeafTwSecPf
