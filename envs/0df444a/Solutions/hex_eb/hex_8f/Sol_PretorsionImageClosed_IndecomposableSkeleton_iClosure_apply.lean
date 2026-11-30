-- Prove2me | solution 1 for PretorsionImageClosed.IndecomposableSkeleton.iClosure_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T07:34:23.803901+00:00
-- url     : https://prove2.me/submissions/a0080259-2b97-4e2d-8848-fa62ae361f3d

module
public import Definitions.hex_66.hex_a2.Def_PretorsionImageClosed_IndecomposableClosures_Subcategories
public import Definitions.hex_1e.hex_71.Def_PretorsionImageClosed_IndecomposableClosures_SplitProjective
public import Definitions.hex_24.hex_11.Def_PretorsionImageClosed_ConvexGeometry_Compact
public import Definitions.hex_44.hex_63.Def_PretorsionImageClosed_Realizations_LeastRealization
public import Definitions.hex_18.hex_5b.Def_PretorsionImageClosed_Length_Modules
public import Definitions.hex_38.hex_97.Def_PretorsionImageClosed_IndecomposableClosures_ImageClosure

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open PretorsionImageClosed PretorsionImageClosed.IndecomposableSkeleton
universe u v w
variable {R : Type u} [Ring R] [IsNoetherianRing R] {ι : Type v}
  (σ : IndecomposableSkeleton.{u, v, w} R ι)
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
namespace PretorsionImageClosed.IndecomposableSkeleton
theorem _root_.solution (S : Set ι) : σ.iClosure S = σ.qClosure S ∩ σ.sClosure S := rfl
end PretorsionImageClosed.IndecomposableSkeleton
