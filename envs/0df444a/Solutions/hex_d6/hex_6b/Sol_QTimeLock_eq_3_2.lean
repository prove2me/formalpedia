-- Prove2me | solution 2 for QTimeLock.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:05:41.324405+00:00
-- url     : https://prove2.me/submissions/a68e405c-1324-4bd2-a9c5-902646bc6efa

import Mathlib
import Definitions.hex_0d.hex_c8.Def_QTimeLock_Grover

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace Sol
open QTimeLock

lemma outer_mulVec {κ : Type} [Fintype κ] (u v w : κ → ℂ) :
    outer u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [outer, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma refl_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (v w : κ → ℂ) :
    reflAbout v *ᵥ w = (2 * (star v ⬝ᵥ w)) • v - w := by
  unfold reflAbout
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

lemma mark_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    markRefl s *ᵥ w = w - (2 * (star (ket s) ⬝ᵥ w)) • ket s := by
  unfold markRefl
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

lemma ket_dot {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star (ket s) ⬝ᵥ w = w s := by
  simp [ket, dotProduct]

lemma dot_ket {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star w ⬝ᵥ ket s = star (w s) := by
  simp [ket, dotProduct]

lemma init_init (N : ℕ) (θ : ℝ) (hN : (N : ℝ) * Real.sin θ ^ 2 ≤ 1) :
    star (initState (Fin N) θ) ⬝ᵥ initState (Fin N) θ = 1 := by
  simp only [dotProduct, Fintype.sum_option, initState, Pi.star_apply, RCLike.star_def,
    Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  push_cast
  ring

end Sol

open QTimeLock in
theorem solution (N : ℕ) (s : Fin N) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hN : (N : ℝ) * Real.sin θ ^ 2 ≤ 1) (q : ℕ) :
    (reflAbout (initState (Fin N) θ) * markRefl (some s)) ^ q *ᵥ initState (Fin N) θ =
      (Real.sin ((2 * q + 1) * θ) : ℂ) • ket (some s) +
        (Real.cos ((2 * q + 1) * θ) : ℂ) • badVec (Fin N) θ s := by
  have hc : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩).ne'
  have hcC : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc
  set I := initState (Fin N) θ with hI
  set S : Option (Fin N) → ℂ := ket (some s) with hS
  have hII : star I ⬝ᵥ I = 1 := Sol.init_init N θ hN
  have hSI : star S ⬝ᵥ I = (Real.sin θ : ℂ) := by rw [hS, Sol.ket_dot]; rfl
  have hIS : star I ⬝ᵥ S = (Real.sin θ : ℂ) := by
    rw [hS, Sol.dot_ket]; show (starRingEnd ℂ) ((Real.sin θ : ℂ)) = _; exact Complex.conj_ofReal _
  have hSS : star S ⬝ᵥ S = 1 := by rw [hS, Sol.ket_dot]; simp [ket]
  have GI : (reflAbout I * markRefl (some s)) *ᵥ I =
      (1 - 4 * (Real.sin θ : ℂ) ^ 2) • I + (2 * (Real.sin θ : ℂ)) • S := by
    rw [← Matrix.mulVec_mulVec, Sol.mark_mulVec, ← hS, hSI, Sol.refl_mulVec, dotProduct_sub,
      dotProduct_smul, hII, hIS]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have GS : (reflAbout I * markRefl (some s)) *ᵥ S =
      (-2 * (Real.sin θ : ℂ)) • I + S := by
    rw [← Matrix.mulVec_mulVec, Sol.mark_mulVec, ← hS, hSS, Sol.refl_mulVec, dotProduct_sub,
      dotProduct_smul, hIS]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  induction q with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    unfold badVec
    ext z
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, ← hI, ← hS]
    field_simp
    ring
  | succ q ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    unfold badVec
    rw [← hI, ← hS, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, GI, GS]
    set α : ℝ := (2 * (q : ℝ) + 1) * θ with hα
    have hα' : (2 * ((q + 1 : ℕ) : ℝ) + 1) * θ = α + 2 * θ := by rw [hα]; push_cast; ring
    rw [hα']
    have hcos' : Real.cos (α + 2 * θ) =
        Real.cos α * (1 - 2 * Real.sin θ ^ 2) - 2 * Real.sin θ * Real.cos θ * Real.sin α := by
      rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.cos α) * Real.sin_sq_add_cos_sq θ
    have hsin' : Real.sin (α + 2 * θ) =
        Real.sin α * (1 - 2 * Real.sin θ ^ 2) + 2 * Real.sin θ * Real.cos θ * Real.cos α := by
      rw [Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.sin α) * Real.sin_sq_add_cos_sq θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hk : Real.cos θ * (Real.cos θ)⁻¹ = 1 := mul_inv_cancel₀ hc
    have E1 : -2 * Real.sin θ * Real.sin α +
        Real.cos α * (Real.cos θ)⁻¹ * (1 - 2 * Real.sin θ ^ 2) =
        Real.cos (α + 2 * θ) * (Real.cos θ)⁻¹ := by
      linear_combination (-(Real.cos θ)⁻¹) * hcos' + (2 * Real.sin θ * Real.sin α) * hk
    have E2 : Real.sin α + Real.cos α * (Real.cos θ)⁻¹ * Real.sin θ =
        Real.sin (α + 2 * θ) - Real.cos (α + 2 * θ) * (Real.cos θ)⁻¹ * Real.sin θ := by
      linear_combination (-1 : ℝ) * hsin' + ((Real.cos θ)⁻¹ * Real.sin θ) * hcos' +
        (2 * Real.sin θ * Real.cos θ * Real.cos α - 2 * Real.sin θ ^ 2 * Real.sin α) * hk +
        (-2 * (Real.cos θ)⁻¹ * Real.sin θ * Real.cos α) * hsc
    have E1c : -2 * (Real.sin θ : ℂ) * (Real.sin α : ℂ) +
        (Real.cos α : ℂ) * (Real.cos θ : ℂ)⁻¹ * (1 - 2 * (Real.sin θ : ℂ) ^ 2) =
        (Real.cos (α + 2 * θ) : ℂ) * (Real.cos θ : ℂ)⁻¹ := by exact_mod_cast E1
    have E2c : (Real.sin α : ℂ) + (Real.cos α : ℂ) * (Real.cos θ : ℂ)⁻¹ * (Real.sin θ : ℂ) =
        (Real.sin (α + 2 * θ) : ℂ) -
          (Real.cos (α + 2 * θ) : ℂ) * (Real.cos θ : ℂ)⁻¹ * (Real.sin θ : ℂ) := by
      exact_mod_cast E2
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (I z) * E1c + (S z) * E2c
