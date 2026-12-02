-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldPath_avoid_duplicate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:39.600984+00:00
-- url     : https://prove2.me/submissions/807a2d09-484b-47a2-87ef-5b976b65dcc0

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
    (r : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) x y)
    (hr : ∀ z ∈ unfoldPathEdges L e₀ r,
      ∃ f : AllArrow (V := V), z = Sum.inl f) :
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse L e₀
    foldSymmPathAvoid (qV := unfoldQuiver L e₀)
      (allArrowOf (unfoldDuplicateForward L e₀))
      ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)).mapPath r) := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  induction r with
  | nil =>
      simp [foldSymmPathAvoid]
  | cons r e ih =>
      have htail : ∀ z ∈ unfoldPathEdges L e₀ r,
          ∃ f : AllArrow (V := V), z = Sum.inl f := by
        intro z hz
        apply hr z
        change z ∈ unfoldPathEdges L e₀ r ++ [e.1]
        exact List.mem_append.mpr (Or.inl hz)
      have he : ∃ f : AllArrow (V := V), e.1 = Sum.inl f := by
        apply hr e.1
        change e.1 ∈ unfoldPathEdges L e₀ r ++ [e.1]
        exact List.mem_append.mpr (Or.inr (by simp))
      have hih := ih htail
      obtain ⟨f, hf⟩ := he
      have hne : allArrowOf e ≠
          allArrowOf (unfoldDuplicateForward L e₀) := by
        intro h
        have h' := congrArg (fun z : AllArrow
            (V := UnfoldVertex (allArrowSource e₀)) => z.2.2.1) h
        change e.1 = Sum.inr false at h'
        rw [hf] at h'
        cases h'
      have hne' : allArrowOf e ≠
          allArrowReverse (allArrowOf (unfoldDuplicateForward L e₀)) := by
        intro h
        have h' := congrArg (fun z : AllArrow
            (V := UnfoldVertex (allArrowSource e₀)) => z.2.2.1) h
        change e.1 = Sum.inr true at h'
        rw [hf] at h'
        cases h'
      change foldSymmPathAvoid (qV := unfoldQuiver L e₀)
        (allArrowOf (unfoldDuplicateForward L e₀))
        (((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀)).mapPath r).cons
          ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver L e₀)).map e))
      simpa only [foldSymmPathAvoid] using ⟨hih, hne, hne'⟩
end MarshallHall.GeneralGrushko
