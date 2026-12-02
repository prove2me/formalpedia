-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfold_old_incident_color
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:01.443178+00:00
-- url     : https://prove2.me/submissions/4979b909-527e-4c51-91f5-75bc520a2faa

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
    (e : @AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀))
    (h : unfoldOldIncident L e₀ e) :
    binarySumIndex (G := G) (H := H)
        (unfoldEdgeLabel L e₀ e.2.2.1) =
      unfoldEdgeColor L e₀ := by
  rcases e with ⟨x, y, e⟩
  rcases e with ⟨edge, hs, ht⟩
  change x = unfoldOld (allArrowSource e₀) ∨
    y = unfoldOld (allArrowSource e₀) at h
  cases edge with
  | inl e =>
      have hc : unfoldEdgeColor L e = unfoldEdgeColor L e₀ := by
        rcases h with h | h
        · have hsold :
              unfoldVertexAt L (allArrowSource e₀) e₀
                (allArrowSource e) (unfoldEdgeColor L e) =
              unfoldOld (allArrowSource e₀) := by
            exact hs.trans h
          exact (unfoldVertexAt_eq_old_iff L (allArrowSource e₀) e₀
            (allArrowSource e) (unfoldEdgeColor L e)).mp hsold |>.2
        · have htold :
              unfoldVertexAt L (allArrowSource e₀) e₀
                (allArrowTarget e) (unfoldEdgeColor L e) =
              unfoldOld (allArrowSource e₀) := by
            exact ht.trans h
          exact (unfoldVertexAt_eq_old_iff L (allArrowSource e₀) e₀
            (allArrowTarget e) (unfoldEdgeColor L e)).mp htold |>.2
      exact hc
  | inr b =>
      cases b <;>
        simp [unfoldEdgeLabel, unfoldEdgeColor, binarySumIndex_factorWordInv]
end MarshallHall.GeneralGrushko
