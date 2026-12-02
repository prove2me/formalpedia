-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfold_duplicate_safe_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:28:55.928452+00:00
-- url     : https://prove2.me/submissions/7df70521-ebaf-46ad-a359-87da0412077a

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_66.hex_7d.Thm_MarshallHall_GeneralGrushko_unfoldSymmMonochromaticPath_edges_original
import Theorems.hex_d0.hex_9f.Thm_MarshallHall_GeneralGrushko_unfoldPath_avoid_duplicate
import Theorems.hex_84.hex_fd.Thm_MarshallHall_GeneralGrushko_unfoldDuplicateFoldPath_read

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _)
      (show V from allArrowTarget e₀)
      b)
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀))
    (hread : L.symmPathRead q =
      (separatedMap (allArrowLabel L e₀))⁻¹) :
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse L e₀
    foldSymmPathAvoid (qV := unfoldQuiver L e₀)
        (allArrowOf (unfoldDuplicateForward L e₀))
        ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀)).mapPath
          (unfoldSymmMonochromaticPath L e₀
            (unfoldEdgeColor L e₀) q hq)) ∧
      (unfoldLabelling L e₀).symmPathRead
        (unfoldDuplicateFoldPath L e₀ q hq) = 1 := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  constructor
  · exact unfoldPath_avoid_duplicate L e₀
      (unfoldSymmMonochromaticPath L e₀
        (unfoldEdgeColor L e₀) q hq)
      (unfoldSymmMonochromaticPath_edges_original L e₀
        (unfoldEdgeColor L e₀) q hq)
  · rw [unfoldDuplicateFoldPath_read L e₀ q hq, hread,
      mul_inv_cancel]
end MarshallHall.GeneralGrushko
