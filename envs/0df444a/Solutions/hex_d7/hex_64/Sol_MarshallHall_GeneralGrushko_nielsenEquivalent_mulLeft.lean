-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenEquivalent_mulLeft
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:09:04.414172+00:00
-- url     : https://prove2.me/submissions/1878439e-21bb-4e58-9d78-33d1f5c0524e

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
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
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {A : Type*} [Group A] {n : ℕ}
    (x : Fin n → A) (i j : Fin n) (hij : i ≠ j) :
    NielsenEquivalent x (Function.update x i (x j * x i)) := by
  let y : Fin n → A := Function.update x i (x i)⁻¹
  let z : Fin n → A := Function.update y j (y j)⁻¹
  let w : Fin n → A := Function.update z i (z i * z j)
  let q : Fin n → A := Function.update w i (w i)⁻¹
  let r : Fin n → A := Function.update q j (q j)⁻¹
  have hxy : NielsenStep x y := NielsenStep.invert i rfl
  have hyz : NielsenStep y z := NielsenStep.invert j rfl
  have hzw : NielsenStep z w := NielsenStep.mulRight i j hij rfl
  have hwq : NielsenStep w q := NielsenStep.invert i rfl
  have hqr : NielsenStep q r := NielsenStep.invert j rfl
  have hxyzw : NielsenEquivalent x w :=
    Relation.ReflTransGen.trans
      (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hxy)
        (Relation.ReflTransGen.single hyz))
      (Relation.ReflTransGen.single hzw)
  have hxyzwq : NielsenEquivalent x q :=
    Relation.ReflTransGen.trans hxyzw (Relation.ReflTransGen.single hwq)
  have hxyzwqr : NielsenEquivalent x r :=
    Relation.ReflTransGen.trans hxyzwq (Relation.ReflTransGen.single hqr)
  have hr : r = Function.update x i (x j * x i) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [r, q, w, z, y, hij, hij.symm]
    · by_cases hkj : k = j
      · subst k
        simp [r, q, w, z, y, hki, hij]
      · simp [r, q, w, z, y, hki, hkj, hij]
  rw [← hr]
  exact hxyzwqr
end MarshallHall.GeneralGrushko
