-- Prove2me | solution 1 for QTimeLock.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:02:37.030335+00:00
-- url     : https://prove2.me/submissions/6218386f-8cdf-4b41-a9ef-ea4fcc47b893

import Mathlib
import Definitions.hex_0d.hex_c8.Def_QTimeLock_Grover

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QTimeLock.Eq3

theorem outer_mulVec {κ : Type} [Fintype κ] (u v w : κ → ℂ) :
    outer u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [outer, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem reflAbout_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (v w : κ → ℂ) :
    reflAbout v *ᵥ w = (2 * (star v ⬝ᵥ w)) • v - w := by
  simp [reflAbout, Matrix.sub_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

theorem markRefl_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    markRefl s *ᵥ w = w - (2 * (star (ket s) ⬝ᵥ w)) • ket s := by
  simp [markRefl, Matrix.sub_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

theorem ket_dot {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star (ket s) ⬝ᵥ w = w s := by
  simp [dotProduct, ket]

theorem init_dot_ket (N : ℕ) (s : Fin N) (θ : ℝ) :
    star (initState (Fin N) θ) ⬝ᵥ ket (some s) = (Real.sin θ : ℂ) := by
  simp only [dotProduct, ket, Pi.star_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, initState]
  exact Complex.conj_ofReal _

theorem init_dot_init (N : ℕ) (θ : ℝ) (hN : (N : ℝ) * Real.sin θ ^ 2 ≤ 1) :
    star (initState (Fin N) θ) ⬝ᵥ initState (Fin N) θ = 1 := by
  simp only [dotProduct, Fintype.sum_option, initState, Pi.star_apply, Fintype.card_fin]
  simp only [Complex.star_def, Complex.conj_ofReal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  push_cast; ring

/-- The scalar identity behind one Grover step. -/
theorem scalar_step (x y S C s c : ℂ) (hc : c ≠ 0) (h1 : s ^ 2 + c ^ 2 = 1) :
    S * (y - 2 * s * x) + C * (c⁻¹ * ((1 - 4 * s ^ 2) * x + 2 * s * y - s * (y - 2 * s * x))) =
      (S * (c ^ 2 - s ^ 2) + C * (2 * s * c)) * y +
        (C * (c ^ 2 - s ^ 2) - S * (2 * s * c)) * (c⁻¹ * (x - s * y)) := by
  field_simp
  linear_combination (-(C * x + (S * c + C * s) * y)) * h1

end QTimeLock.Eq3

open QTimeLock QTimeLock.Eq3 in
theorem solution (N : ℕ) (s : Fin N) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hN : (N : ℝ) * Real.sin θ ^ 2 ≤ 1) (q : ℕ) :
    (reflAbout (initState (Fin N) θ) * markRefl (some s)) ^ q *ᵥ initState (Fin N) θ =
      (Real.sin ((2 * q + 1) * θ) : ℂ) • ket (some s) +
        (Real.cos ((2 * q + 1) * θ) : ℂ) • badVec (Fin N) θ s := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩).ne'
  have hc : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos
  have h1 : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  set I := initState (Fin N) θ with hI
  set e : Option (Fin N) → ℂ := ket (some s) with he
  have hIe : star I ⬝ᵥ e = (Real.sin θ : ℂ) := init_dot_ket N s θ
  have hII : star I ⬝ᵥ I = 1 := init_dot_init N θ hN
  have heI : star e ⬝ᵥ I = (Real.sin θ : ℂ) := by rw [he, ket_dot]; rfl
  have hee : star e ⬝ᵥ e = 1 := by rw [he, ket_dot]; simp [ket]
  have hGe : (reflAbout I * markRefl (some s)) *ᵥ e = e - (2 * (Real.sin θ : ℂ)) • I := by
    rw [← Matrix.mulVec_mulVec, markRefl_mulVec, ← he, hee, reflAbout_mulVec]
    ext i
    simp [dotProduct_sub, dotProduct_smul, hIe]
    ring
  have hGI : (reflAbout I * markRefl (some s)) *ᵥ I =
      (1 - 4 * (Real.sin θ : ℂ) ^ 2) • I + (2 * (Real.sin θ : ℂ)) • e := by
    rw [← Matrix.mulVec_mulVec, markRefl_mulVec, ← he, heI, reflAbout_mulVec]
    ext i
    simp [dotProduct_sub, dotProduct_smul, hIe, hII]
    ring
  induction q with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, mul_zero, zero_add, one_mul, badVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hI, ← he]
    field_simp
    ring
  | succ q ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    have hs : Real.sin ((2 * ((q + 1 : ℕ) : ℝ) + 1) * θ) =
        Real.sin ((2 * q + 1) * θ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
          Real.cos ((2 * q + 1) * θ) * (2 * Real.sin θ * Real.cos θ) := by
      have : (2 * ((q + 1 : ℕ) : ℝ) + 1) * θ = (2 * q + 1) * θ + 2 * θ := by push_cast; ring
      rw [this, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul', ]
    have hcq : Real.cos ((2 * ((q + 1 : ℕ) : ℝ) + 1) * θ) =
        Real.cos ((2 * q + 1) * θ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
          Real.sin ((2 * q + 1) * θ) * (2 * Real.sin θ * Real.cos θ) := by
      have : (2 * ((q + 1 : ℕ) : ℝ) + 1) * θ = (2 * q + 1) * θ + 2 * θ := by push_cast; ring
      rw [this, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']
    rw [hs, hcq]
    simp only [badVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, ← hI, ← he,
      hGe, hGI]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    exact scalar_step (I i) (e i) _ _ _ _ hc h1
