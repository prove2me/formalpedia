-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldSymmEdgePath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:20:23.893725+00:00
-- url     : https://prove2.me/submissions/8db8e7b9-0edd-4c09-a5fa-ae36baf5a000

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_21.hex_6d.Thm_MarshallHall_GeneralGrushko_foldSymmOrdinaryArrowPath_read
import Theorems.hex_b0.hex_3f.Thm_MarshallHall_GeneralGrushko_foldSymmOrdinaryPath_read
import Theorems.hex_ea.hex_f3.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_pathRead_cast
import Theorems.hex_50.hex_c1.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_reverse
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
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {a b : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q)
    (hread : L.symmPathRead q =
      (separatedMap (allArrowLabel L e₀))⁻¹) :
    (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling L e₀) _ _
      (foldSymmEdgePath e₀ ha e q hq)) =
      separatedMap (L.symmLabel e) := by
  classical
  cases e with
  | inl f =>
      by_cases h : allArrowOf f = e₀
      · simp only [foldSymmEdgePath, dif_pos h,
          BinaryLabelling.pathRead_cast]
        have hordinary := foldSymmOrdinaryPath_read (a := a) (b := b)
          L e₀ q.reverse (foldSymmPathAvoid_reverse e₀ q hq)
        have hlabel : L.label f = allArrowLabel L e₀ := by
          calc
            L.label f = allArrowLabel L (allArrowOf f) := by rfl
            _ = allArrowLabel L e₀ := congrArg (allArrowLabel L) h
        calc
          _ = L.symmPathRead q.reverse := hordinary
          _ = separatedMap (allArrowLabel L e₀) := by
            rw [L.symmPathRead_reverse, hread, inv_inv]
          _ = separatedMap (L.label f) := by rw [hlabel]
          _ = separatedMap (L.symmLabel (Sum.inl f)) := by rfl
      · by_cases h' : allArrowOf f = allArrowReverse e₀
        · simp only [foldSymmEdgePath, dif_neg h, dif_pos h',
            BinaryLabelling.pathRead_cast]
          have hordinary := foldSymmOrdinaryPath_read (a := a) (b := b)
            L e₀ q hq
          have hlabel : L.label f =
              factorWordInv (allArrowLabel L e₀) := by
            calc
              L.label f = allArrowLabel L (allArrowOf f) := by rfl
              _ = allArrowLabel L (allArrowReverse e₀) :=
                congrArg (allArrowLabel L) h'
              _ = factorWordInv (allArrowLabel L e₀) := by
                change L.label (Quiver.reverse (allArrowHom e₀)) =
                  factorWordInv (L.label (allArrowHom e₀))
                exact L.reverse_label (allArrowHom e₀)
          calc
            _ = L.symmPathRead q := hordinary
            _ = (separatedMap (allArrowLabel L e₀))⁻¹ := hread
            _ = separatedMap (factorWordInv (allArrowLabel L e₀)) := by
              rw [separatedMap_factorWordInv]
            _ = separatedMap (L.label f) := by rw [hlabel]
            _ = separatedMap (L.symmLabel (Sum.inl f)) := by rfl
        · simpa only [foldSymmEdgePath, dif_neg h, dif_neg h'] using
            (foldSymmOrdinaryArrowPath_read L e₀ (Sum.inl f) h h')
  | inr f =>
      by_cases h : allArrowOf f = e₀
      · simp only [foldSymmEdgePath, dif_pos h,
          BinaryLabelling.pathRead_cast]
        have hordinary := foldSymmOrdinaryPath_read (a := a) (b := b)
          L e₀ q hq
        have hlabel : L.label f = allArrowLabel L e₀ := by
          calc
            L.label f = allArrowLabel L (allArrowOf f) := by rfl
            _ = allArrowLabel L e₀ := congrArg (allArrowLabel L) h
        calc
          _ = L.symmPathRead q := hordinary
          _ = (separatedMap (allArrowLabel L e₀))⁻¹ := hread
          _ = separatedMap (factorWordInv (allArrowLabel L e₀)) := by
            rw [separatedMap_factorWordInv]
          _ = separatedMap (factorWordInv (L.label f)) := by rw [hlabel]
          _ = separatedMap (L.symmLabel (Sum.inr f)) := by rfl
      · by_cases h' : allArrowOf f = allArrowReverse e₀
        · simp only [foldSymmEdgePath, dif_neg h, dif_pos h',
            BinaryLabelling.pathRead_cast]
          have hordinary := foldSymmOrdinaryPath_read (a := a) (b := b)
            L e₀ q.reverse (foldSymmPathAvoid_reverse e₀ q hq)
          have hlabel : L.label f =
              factorWordInv (allArrowLabel L e₀) := by
            calc
              L.label f = allArrowLabel L (allArrowOf f) := by rfl
              _ = allArrowLabel L (allArrowReverse e₀) :=
                congrArg (allArrowLabel L) h'
              _ = factorWordInv (allArrowLabel L e₀) := by
                change L.label (Quiver.reverse (allArrowHom e₀)) =
                  factorWordInv (L.label (allArrowHom e₀))
                exact L.reverse_label (allArrowHom e₀)
          calc
            _ = L.symmPathRead q.reverse := hordinary
            _ = separatedMap (allArrowLabel L e₀) := by
              rw [L.symmPathRead_reverse, hread, inv_inv]
            _ = separatedMap (factorWordInv (L.label f)) := by
              rw [hlabel]
              simp
            _ = separatedMap (L.symmLabel (Sum.inr f)) := by rfl
        · simpa only [foldSymmEdgePath, dif_neg h, dif_neg h'] using
            (foldSymmOrdinaryArrowPath_read L e₀ (Sum.inr f) h h')
end MarshallHall.GeneralGrushko
