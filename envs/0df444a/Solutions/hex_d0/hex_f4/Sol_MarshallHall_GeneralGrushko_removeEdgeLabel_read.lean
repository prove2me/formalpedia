-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.removeEdgeLabel_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:29:23.661169+00:00
-- url     : https://prove2.me/submissions/04a1c63a-b330-47ea-adf1-d65f221d7d91

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Theorems.hex_b2.hex_9f.Thm_MarshallHall_GeneralGrushko_separatedMap_factorMul
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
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


attribute [local simp] MarshallHall.GeneralGrushko.removePath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removePath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_vertex
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀) :
    separatedMap (removeEdgeLabel L e₀ ha hn color hmono e) =
      (removePotential (v := v) L e₀ color (allArrowSource e.1))⁻¹ *
        separatedMap (allArrowLabel L e.1) *
        removePotential (v := v) L e₀ color (allArrowTarget e.1) := by
  classical
  let g₀ := allArrowLabel L e₀
  let l := allArrowLabel L e.1
  have hg : binarySumIndex (G := G) (H := H) g₀ = color := by
    exact hmono e₀ (Or.inl ha)
  by_cases hs : allArrowSource e.1 = v
  · have hl : binarySumIndex (G := G) (H := H) l = color :=
      hmono e.1 (Or.inl hs)
    by_cases ht : allArrowTarget e.1 = v
    · have hxy : binarySumIndex (G := G) (H := H)
          (factorWordInv g₀) = binarySumIndex (G := G) (H := H) l := by
        rw [binarySumIndex_factorWordInv, hl, hg]
      have hxy' : binarySumIndex (G := G) (H := H)
          (factorMul (factorWordInv g₀) l) =
            binarySumIndex (G := G) (H := H) g₀ := by
        rw [binarySumIndex_factorMul _ _ hxy,
          binarySumIndex_factorWordInv]
      rw [removeEdgeLabel_eq_source_target L e₀ ha hn color hmono e hs ht]
      rw [separatedMap_factorMul _ _ hxy', separatedMap_factorMul _ _ hxy]
      simp [removePotential, hs, ht, g₀, l, separatedMap_factorWordInv,
        mul_assoc]
    · have hxy : binarySumIndex (G := G) (H := H)
          (factorWordInv g₀) = binarySumIndex (G := G) (H := H) l := by
        rw [binarySumIndex_factorWordInv, hl, hg]
      rw [removeEdgeLabel_eq_source_only L e₀ ha hn color hmono e hs ht]
      rw [separatedMap_factorMul _ _ hxy]
      simp [removePotential, hs, ht, g₀, l, separatedMap_factorWordInv,
        mul_assoc]
  · by_cases ht : allArrowTarget e.1 = v
    · have hl : binarySumIndex (G := G) (H := H) l = color :=
        hmono e.1 (Or.inr ht)
      have hxy : binarySumIndex (G := G) (H := H) l =
          binarySumIndex (G := G) (H := H) g₀ := by
        rw [hl, hg]
      rw [removeEdgeLabel_eq_target_only L e₀ ha hn color hmono e hs ht]
      rw [separatedMap_factorMul _ _ hxy]
      simp [removePotential, hs, ht, g₀, l, mul_assoc]
    · rw [removeEdgeLabel_eq_neither L e₀ ha hn color hmono e hs ht]
      simp [removePotential, hs, ht, g₀, l, mul_assoc]
end MarshallHall.GeneralGrushko
