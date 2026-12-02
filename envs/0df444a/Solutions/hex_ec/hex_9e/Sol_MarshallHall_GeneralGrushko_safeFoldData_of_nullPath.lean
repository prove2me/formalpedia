-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.safeFoldData_of_nullPath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:24.18648+00:00
-- url     : https://prove2.me/submissions/13ed93ad-1b2e-4e9c-8433-c8ccb1168d70

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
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
    (p : @Quiver.Path V _ a b) (hp : L.pathRead p = 1)
    (hdecomp : ∃ (c : V) (e : a ⟶ c) (q : @Quiver.Path V _ c b),
      p = e.toPath.comp q ∧ foldPathAvoid (allArrowOf e) q) :
    ∃ (c : V) (e : a ⟶ c) (q : @Quiver.Path V _ c b),
      p = e.toPath.comp q ∧ foldPathAvoid (allArrowOf e) q ∧
        L.pathRead q =
          (separatedMap (allArrowLabel L (allArrowOf e)))⁻¹ := by
  obtain ⟨c, e, q, hpq, hq⟩ := hdecomp
  refine ⟨c, e, q, hpq, hq, ?_⟩
  have hprod : L.pathRead e.toPath * L.pathRead q = 1 := by
    calc
      L.pathRead e.toPath * L.pathRead q =
          L.pathRead (e.toPath.comp q) :=
        (L.pathRead_comp e.toPath q).symm
      _ = L.pathRead p := by rw [hpq]
      _ = 1 := hp
  have hq' : L.pathRead q = (L.pathRead e.toPath)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  simpa [allArrowLabel] using hq'
end MarshallHall.GeneralGrushko
