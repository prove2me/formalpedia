-- Prove2me | solution 1 for GlobalTheory.two_mul_functional_eq_sum_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:52.506807+00:00
-- url     : https://prove2.me/submissions/dc610e7f-c2f2-4f58-8742-48f05b64f326

import Mathlib
import Definitions.hex_1a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFormSumOfSquares
import Theorems.hex_3d.hex_de.Thm_GlobalTheory_exists_coord_family_of_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped BigOperators
namespace GlobalTheory
theorem _root_.solution (X : Type) [AddCommGroup X] [Module.Finite ℤ X]
    (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) :
    ∃ (m : ℕ) (y : Fin m → X) (a : Fin m → ℤ), ∀ β : LinearMap.BilinForm ℤ X,
      (∀ u v, β u v = β v u) → 2 * ℓ β = ∑ i, a i * β (y i) (y i) := by
  classical
  obtain ⟨n, e, c, hc⟩ := exists_coord_family_of_finite X
  let B : Fin n → Fin n → LinearMap.BilinForm ℤ X := fun i j => (c i).smulRight (c j)
  have hB : ∀ i j x z, B i j x z = c i x * c j z := by
    intro i j x z; simp [B]
  have hexp : ∀ β : LinearMap.BilinForm ℤ X,
      ℓ β = ∑ i, ∑ j, β (e i) (e j) * ℓ (B i j) := by
    intro β
    have hβ : β = ∑ i, ∑ j, β (e i) (e j) • B i j := by
      ext x z
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hB, smul_eq_mul]
      rw [show β x z = β.flip z x from rfl, hc (β.flip z) x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show β.flip z (e i) = β (e i) z from rfl, hc (β (e i)) z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    conv_lhs => rw [hβ]
    simp [map_sum, map_smul, smul_eq_mul]
  let ι := (Fin n × Fin n) × Fin 3
  let Y : ι → X := fun p => ![e p.1.1 + e p.1.2, e p.1.1, e p.1.2] p.2
  let A : ι → ℤ := fun p => ![ℓ (B p.1.1 p.1.2), -ℓ (B p.1.1 p.1.2), -ℓ (B p.1.1 p.1.2)] p.2
  have key : ∀ β : LinearMap.BilinForm ℤ X, (∀ u v, β u v = β v u) →
      2 * ℓ β = ∑ p : ι, A p * β (Y p) (Y p) := by
    intro β hs
    rw [hexp β, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.sum_univ_three, Y, A, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, LinearMap.add_apply]
    rw [hs (e j) (e i)]
    ring
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => Y (eqv.symm k), fun k => A (eqv.symm k), fun β hs => ?_⟩
  rw [key β hs]
  exact (Equiv.sum_comp eqv.symm (fun p => A p * β (Y p) (Y p))).symm
end GlobalTheory
