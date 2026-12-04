-- Prove2me | solution 1 for CtxSearchTSR.eq_33_trace_change
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:31:15.768541+00:00
-- url     : https://prove2.me/submissions/3235acba-e03a-4eee-aa86-7fafc5f27c00

import Mathlib
import Definitions.hex_9f.hex_92.Def_CtxSearchTSR_Algorithm2
import Definitions.hex_1c.hex_66.Def_CtxSearchTSR_Potentials
open Matrix

open CtxSearchTSR

namespace CtxSearchTSRAux

theorem sym {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : Rᵀ = R := by
  have h := hR.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem a_pos {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) : 0 < quadA R x := by
  have h := hR.dotProduct_mulVec_pos hx
  simpa [quadA, dirU] using h

theorem isUnit_det {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : IsUnit R.det :=
  isUnit_iff_ne_zero.mpr hR.det_pos.ne'

theorem mulVec_eq_vecMul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef)
    (x : Fin d → ℝ) : R *ᵥ x = x ᵥ* R := by
  have h := Matrix.mulVec_transpose R x
  rwa [sym R hR] at h

theorem u_vecMul_inv {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ) :
    dirU R x ᵥ* R⁻¹ = x := by
  unfold dirU
  rw [mulVec_eq_vecMul R hR, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_det R hR),
    Matrix.vecMul_one]

theorem outer_mulVec {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  simp

theorem u_dot_x {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    dirU R x ⬝ᵥ x = quadA R x := by
  unfold quadA
  exact dotProduct_comm _ _

theorem u_dot_u {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    dirU R x ⬝ᵥ dirU R x = radius R x ^ 2 := by
  unfold radius eucNorm
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem q_cases (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    e * Y = 1 ∨ e * Y = -1 := by
  rcases he with rfl | rfl <;> rcases hY with rfl | rfl <;> norm_num

theorem three_sub_pos (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    0 < 3 - e * Y := by
  rcases q_cases e Y he hY with h | h <;> rw [h] <;> norm_num

theorem inv_update {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    ((update s x e Y).R)⁻¹ = s.R⁻¹ - (e * Y / (3 * quadA s.R x)) • Matrix.vecMulVec x x := by
  have ha := a_pos s.R hR x hx
  have h3 := three_sub_pos e Y he hY
  apply Matrix.inv_eq_right_inv
  show (s.R + (e * Y / (quadA s.R x * (3 - e * Y))) •
      Matrix.vecMulVec (dirU s.R x) (dirU s.R x)) *
      (s.R⁻¹ - (e * Y / (3 * quadA s.R x)) • Matrix.vecMulVec x x) = 1
  have e1 : s.R * Matrix.vecMulVec x x = Matrix.vecMulVec (dirU s.R x) x := by
    rw [Matrix.mul_vecMulVec]; rfl
  have e2 : Matrix.vecMulVec (dirU s.R x) (dirU s.R x) * s.R⁻¹ =
      Matrix.vecMulVec (dirU s.R x) x := by
    rw [Matrix.vecMulVec_mul, u_vecMul_inv s.R hR]
  have e3 : Matrix.vecMulVec (dirU s.R x) (dirU s.R x) * Matrix.vecMulVec x x =
      quadA s.R x • Matrix.vecMulVec (dirU s.R x) x := by
    rw [Matrix.vecMulVec_mul_vecMulVec, u_dot_x, Matrix.vecMulVec_smul]
  rw [add_mul, mul_sub, mul_sub, Matrix.mul_nonsing_inv _ (isUnit_det s.R hR),
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, e1, e2, e3]
  have key : e * Y / (quadA s.R x * (3 - e * Y)) - e * Y / (3 * quadA s.R x) -
      e * Y / (quadA s.R x * (3 - e * Y)) * (e * Y / (3 * quadA s.R x)) * quadA s.R x = 0 := by
    field_simp
    ring
  set c := e * Y / (quadA s.R x * (3 - e * Y))
  set k := e * Y / (3 * quadA s.R x)
  set V := Matrix.vecMulVec (dirU s.R x) x
  have : (1 : Matrix (Fin d) (Fin d) ℝ) - k • V + (c • V - c • k • quadA s.R x • V) =
      1 + (c - k - c * k * quadA s.R x) • V := by module
  rw [this, key, zero_smul, add_zero]

theorem radius_update {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    radius (update s x e Y).R x = 3 / (3 - e * Y) * radius s.R x := by
  have ha := a_pos s.R hR x hx
  have h3 := three_sub_pos e Y he hY
  have hu : dirU (update s x e Y).R x = (3 / (3 - e * Y)) • dirU s.R x := by
    show (s.R + (e * Y / (quadA s.R x * (3 - e * Y))) •
      Matrix.vecMulVec (dirU s.R x) (dirU s.R x)) *ᵥ x = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, outer_mulVec, u_dot_x, smul_smul]
    have hc : 3 / (3 - e * Y) = 1 + e * Y / (quadA s.R x * (3 - e * Y)) * quadA s.R x := by
      field_simp
      ring
    rw [hc, add_smul, one_smul]
    rfl
  have hl : 0 ≤ 3 / (3 - e * Y) := by positivity
  unfold radius eucNorm
  rw [hu, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hl]

end CtxSearchTSRAux

theorem solution {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    Matrix.trace ((update s x e Y).R - s.R) =
        e * Y * radius s.R x ^ 2 / (quadA s.R x * (3 - e * Y)) ∧
      e * Y * radius s.R x ^ 2 / (quadA s.R x * (3 - e * Y)) =
        radius s.R x / quadA s.R x * (radius (update s x e Y).R x - radius s.R x) := by
  have ha := CtxSearchTSRAux.a_pos s.R hR x hx
  have h3 := CtxSearchTSRAux.three_sub_pos e Y he hY
  constructor
  · show Matrix.trace (s.R + (e * Y / (quadA s.R x * (3 - e * Y))) •
      Matrix.vecMulVec (dirU s.R x) (dirU s.R x) - s.R) = _
    rw [add_sub_cancel_left, Matrix.trace_smul, Matrix.trace_vecMulVec,
      CtxSearchTSRAux.u_dot_u, smul_eq_mul]
    ring
  · rw [CtxSearchTSRAux.radius_update s hR x hx e Y he hY]
    field_simp
    ring
