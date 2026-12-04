-- Prove2me | solution 1 for CtxSearchTSR.eq_32
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:25:53.638124+00:00
-- url     : https://prove2.me/submissions/8bc4c99a-d97d-415c-91c0-ef927a4e0f9e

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

theorem inv_mulVec_u {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ) :
    R⁻¹ *ᵥ dirU R x = x := by
  unfold dirU
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det R hR), Matrix.one_mulVec]

theorem quad {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x w : Fin d → ℝ)
    (δ k : ℝ) :
    (w - δ • dirU R x) ⬝ᵥ ((R⁻¹ - k • Matrix.vecMulVec x x) *ᵥ (w - δ • dirU R x)) =
      w ⬝ᵥ (R⁻¹ *ᵥ w) - 2 * δ * (x ⬝ᵥ w) + δ ^ 2 * quadA R x -
        k * (x ⬝ᵥ w - δ * quadA R x) ^ 2 := by
  have h1 : x ⬝ᵥ (w - δ • dirU R x) = x ⬝ᵥ w - δ * quadA R x := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rfl
  have h2 : dirU R x ⬝ᵥ (R⁻¹ *ᵥ w) = x ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, u_vecMul_inv R hR]
  have h3 : w ⬝ᵥ x = x ⬝ᵥ w := dotProduct_comm _ _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, outer_mulVec, h1, Matrix.mulVec_sub,
    Matrix.mulVec_smul, inv_mulVec_u R hR]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    h2, h3, u_dot_x]
  ring

theorem r_pos {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) : 0 < radius R x := by
  have ha := a_pos R hR x hx
  have h0 : 0 ≤ radius R x := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le h0 with h | h
  · exfalso
    have h2 : dirU R x ⬝ᵥ dirU R x = 0 := by rw [u_dot_u, ← h]; ring
    have h3 : dirU R x = 0 := dotProduct_self_eq_zero.mp h2
    have h4 : quadA R x = 0 := by unfold quadA; rw [h3, dotProduct_zero]
    linarith
  · exact h

end CtxSearchTSRAux

theorem solution {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (z : Fin d → ℝ) (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    Phi (update s x e Y).m (update s x e Y).R z - Phi s.m s.R z =
      radius s.R x / quadA s.R x *
        (phi (x ⬝ᵥ (update s x e Y).m) (radius (update s x e Y).R x) (x ⬝ᵥ z) -
          phi (x ⬝ᵥ s.m) (radius s.R x) (x ⬝ᵥ z)) := by
  open CtxSearchTSRAux in
  have ha := a_pos s.R hR x hx
  have h3 := three_sub_pos e Y he hY
  have hr := r_pos s.R hR x hx
  have htr : Matrix.trace (update s x e Y).R - Matrix.trace s.R =
      e * Y * radius s.R x ^ 2 / (quadA s.R x * (3 - e * Y)) := by
    rw [← Matrix.trace_sub]
    show Matrix.trace (s.R + (e * Y / (quadA s.R x * (3 - e * Y))) •
      Matrix.vecMulVec (dirU s.R x) (dirU s.R x) - s.R) = _
    rw [add_sub_cancel_left, Matrix.trace_smul, Matrix.trace_vecMulVec, u_dot_u, smul_eq_mul]
    ring
  have hm : (update s x e Y).m =
      s.m + (Y * radius s.R x / (quadA s.R x * (3 - e * Y))) • dirU s.R x := rfl
  have hzm : z - (update s x e Y).m =
      (z - s.m) - (Y * radius s.R x / (quadA s.R x * (3 - e * Y))) • dirU s.R x := by
    rw [hm]; abel
  have hxm : x ⬝ᵥ (update s x e Y).m =
      x ⬝ᵥ s.m + Y * radius s.R x / (quadA s.R x * (3 - e * Y)) * quadA s.R x := by
    rw [hm, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rfl
  have hq := quad s.R hR x (z - s.m) (Y * radius s.R x / (quadA s.R x * (3 - e * Y)))
    (e * Y / (3 * quadA s.R x))
  have ht : x ⬝ᵥ (z - s.m) = x ⬝ᵥ z - x ⬝ᵥ s.m := dotProduct_sub _ _ _
  unfold Phi phi
  rw [inv_update s hR x hx e Y he hY, hzm, hq, radius_update s hR x hx e Y he hY, hxm, ht]
  have key : Matrix.trace (update s x e Y).R = Matrix.trace s.R +
      e * Y * radius s.R x ^ 2 / (quadA s.R x * (3 - e * Y)) := by linarith
  rw [key]
  field_simp
  ring
