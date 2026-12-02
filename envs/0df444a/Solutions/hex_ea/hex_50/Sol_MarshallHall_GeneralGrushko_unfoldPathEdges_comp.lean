-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldPathEdges_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:24:44.904599+00:00
-- url     : https://prove2.me/submissions/b4c45873-a95b-4f5c-9628-68dbb4556d51

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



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
    {x y : UnfoldVertex (allArrowSource e₀)}
    (p : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) x y) :
    ∀ {z : UnfoldVertex (allArrowSource e₀)}
      (q : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) y z),
      unfoldPathEdges L e₀
          (@Quiver.Path.comp (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver L e₀) _ _ _ p q) =
        unfoldPathEdges L e₀ p ++ unfoldPathEdges L e₀ q
    := by
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    intro z q
    induction q with
    | nil => simp [unfoldPathEdges]
    | cons q e ih =>
        change unfoldPathEdges L e₀ (p.comp q) ++ [e.1] =
          unfoldPathEdges L e₀ p ++
            (unfoldPathEdges L e₀ q ++ [e.1])
        rw [ih, List.append_assoc]
end MarshallHall.GeneralGrushko
