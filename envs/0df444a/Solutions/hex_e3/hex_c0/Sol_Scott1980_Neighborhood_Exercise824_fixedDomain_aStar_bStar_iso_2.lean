-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise824.fixedDomain_aStar_bStar_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:06.775142+00:00
-- url     : https://prove2.me/submissions/2e4e2df3-e341-4062-9ada-8c334ac00fa0

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_39.hex_bd.Thm_Scott1980_Neighborhood_Exercise824_isFinitaryProjection_aStar_bStar
import Theorems.hex_56.hex_b6.Thm_Scott1980_Neighborhood_Exercise824_binOp_aStar_bStar_left
import Theorems.hex_c1.hex_23.Thm_Scott1980_Neighborhood_Exercise824_binOp_aStar_bStar_right

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E))
    (hst : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      IsFinitaryProjection (binOp s a b) ∧ IsFinitaryProjection (binOp t a b))
    (S T : ApproximableMap E E → ApproximableMap E E → Σ β : Type, NeighborhoodSystem β)
    (hS : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      Nonempty (Fix (binOp s a b) ≃o (S a b).2.Element))
    (hT : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      Nonempty (Fix (binOp t a b) ≃o (T a b).2.Element)) :
    Nonempty (Fix (aStar s t) ≃o (S (aStar s t) (bStar s t)).2.Element) ∧
      Nonempty (Fix (bStar s t) ≃o (T (aStar s t) (bStar s t)).2.Element) := by
  obtain ⟨hFinA, hFinB⟩ := isFinitaryProjection_aStar_bStar s t hst
  have h1 := hS (aStar s t) (bStar s t) hFinA hFinB
  have h2 := hT (aStar s t) (bStar s t) hFinA hFinB
  rw [binOp_aStar_bStar_left] at h1
  rw [binOp_aStar_bStar_right] at h2
  exact ⟨h1, h2⟩
end Scott1980.Neighborhood.Exercise824
