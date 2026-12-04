-- Prove2me | solution 1 for CtxSearchTSR.theorem_2_4_adversarial_contextual_search
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:35:59.391485+00:00
-- url     : https://prove2.me/submissions/0f588606-c123-4496-b77f-a77c6355c57a

import Mathlib
import Definitions.hex_b9.hex_4d.Def_CtxSearchTSR_ExpectedTotalLoss
open Matrix

open CtxSearchTSR

namespace CtxSearchTSRAux

/-- The potential (12): `Φ(m, R, z) = Tr R + (z − m)ᵀ R⁻¹ (z − m)`. -/
noncomputable def Phi {d : ℕ} (m : Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : ℝ :=
  Matrix.trace R + (z - m) ⬝ᵥ (R⁻¹ *ᵥ (z - m))

/-- The one-dimensional potential of Lemma C.1: `φ(m, r, z) = r + (m − z)²/r`. -/
noncomputable def phi (m r z : ℝ) : ℝ := r + (m - z) ^ 2 / r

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

namespace CtxSearchTSRAux

theorem core (m z r y1 ym : ℝ) (hr : 0 < r)
    (H : (y1 = 1 ∧ ym = 1 ∧ r / 2 ≤ z - m) ∨ (y1 = -1 ∧ ym = 1 ∧ z - m < r / 2 ∧ -(r / 2) ≤ z - m) ∨
      (y1 = -1 ∧ ym = -1 ∧ z - m < -(r / 2))) :
    (1 / 6) * ((|z - (m + r / 2 * 1)| + |z - (m + r / 2 * (-1))|) / 2) ≤
        phi m r z - (phi (m + r * y1 / (3 - 1 * y1)) (3 * r / (3 - 1 * y1)) z +
          phi (m + r * ym / (3 - (-1) * ym)) (3 * r / (3 - (-1) * ym)) z) / 2 ∧
      (1 / 6) * ((|z - (m + r / 2 * 1)| + |z - (m + r / 2 * (-1))|) / 2) =
        (1 / 6) * max |z - m| (r / 2) ∧
      (phi (m + r * y1 / (3 - 1 * y1)) (3 * r / (3 - 1 * y1)) z +
          phi (m + r * ym / (3 - (-1) * ym)) (3 * r / (3 - (-1) * ym)) z) / 2 ≤
        phi m r z - r / 12 := by
  have e5 : phi m r z = r + (m - z) ^ 2 / r := rfl
  have hrne : r ≠ 0 := hr.ne'
  rcases H with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, h'⟩ | ⟨rfl, rfl, h⟩
  · have e1 : |z - (m + r / 2 * 1)| = z - m - r / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e2 : |z - (m + r / 2 * (-1))| = z - m + r / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e3 : max |z - m| (r / 2) = z - m := by
      rw [abs_of_nonneg (by linarith)]; exact max_eq_left h
    have e4 : (phi (m + r * 1 / (3 - 1 * 1)) (3 * r / (3 - 1 * 1)) z +
        phi (m + r * 1 / (3 - (-1) * 1)) (3 * r / (3 - (-1) * 1)) z) / 2 =
        5 * r / 4 + (m - z) ^ 2 / r - 2 * (z - m) / 3 := by
      unfold phi
      norm_num
      field_simp
      ring
    rw [e1, e2, e3, e4, e5]
    exact ⟨by linarith, by ring, by linarith⟩
  · have e1 : |z - (m + r / 2 * 1)| = -(z - m - r / 2) := by
      rw [abs_of_neg (by linarith)]; ring
    have e2 : |z - (m + r / 2 * (-1))| = z - m + r / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e3 : max |z - m| (r / 2) = r / 2 :=
      max_eq_right (abs_le.mpr ⟨h', h.le⟩)
    have e4 : (phi (m + r * (-1) / (3 - 1 * (-1))) (3 * r / (3 - 1 * (-1))) z +
        phi (m + r * 1 / (3 - (-1) * 1)) (3 * r / (3 - (-1) * 1)) z) / 2 =
        5 * r / 6 + 4 / 3 * ((m - z) ^ 2 / r) := by
      unfold phi
      norm_num
      field_simp
      ring
    have hD : (m - z) ^ 2 / r ≤ r / 4 := by
      rw [div_le_iff₀ hr]
      nlinarith
    rw [e1, e2, e3, e4, e5]
    exact ⟨by linarith, by ring, by linarith⟩
  · have e1 : |z - (m + r / 2 * 1)| = -(z - m - r / 2) := by
      rw [abs_of_neg (by linarith)]; ring
    have e2 : |z - (m + r / 2 * (-1))| = -(z - m + r / 2) := by
      rw [abs_of_neg (by linarith)]; ring
    have e3 : max |z - m| (r / 2) = -(z - m) := by
      rw [abs_of_neg (by linarith)]; exact max_eq_left (by linarith)
    have e4 : (phi (m + r * (-1) / (3 - 1 * (-1))) (3 * r / (3 - 1 * (-1))) z +
        phi (m + r * (-1) / (3 - (-1) * (-1))) (3 * r / (3 - (-1) * (-1))) z) / 2 =
        5 * r / 4 + (m - z) ^ 2 / r + 2 * (z - m) / 3 := by
      unfold phi
      norm_num
      field_simp
      ring
    rw [e1, e2, e3, e4, e5]
    exact ⟨by linarith, by ring, by linarith⟩

theorem sgn_cases (m z r : ℝ) (hr : 0 < r) :
    (sgn0 (z - (m + r / 2 * 1)) = 1 ∧ sgn0 (z - (m + r / 2 * (-1))) = 1 ∧ r / 2 ≤ z - m) ∨
      (sgn0 (z - (m + r / 2 * 1)) = -1 ∧ sgn0 (z - (m + r / 2 * (-1))) = 1 ∧
        z - m < r / 2 ∧ -(r / 2) ≤ z - m) ∨
      (sgn0 (z - (m + r / 2 * 1)) = -1 ∧ sgn0 (z - (m + r / 2 * (-1))) = -1 ∧
        z - m < -(r / 2)) := by
  unfold sgn0
  by_cases h1 : r / 2 ≤ z - m
  · by_cases h2 : -(r / 2) ≤ z - m
    · left
      exact ⟨if_pos (by linarith), if_pos (by linarith), h1⟩
    · exfalso
      linarith
  · by_cases h2 : -(r / 2) ≤ z - m
    · right; left
      exact ⟨if_neg (by linarith), if_pos (by linarith), by linarith, h2⟩
    · right; right
      exact ⟨if_neg (by linarith), if_neg (by linarith), by linarith⟩

end CtxSearchTSRAux

namespace CtxSearchTSRAux

theorem eq32 {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (z : Fin d → ℝ) (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    Phi (update s x e Y).m (update s x e Y).R z - Phi s.m s.R z =
      radius s.R x / quadA s.R x *
        (phi (x ⬝ᵥ (update s x e Y).m) (radius (update s x e Y).R x) (x ⬝ᵥ z) -
          phi (x ⬝ᵥ s.m) (radius s.R x) (x ⬝ᵥ z)) := by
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

theorem xm_update {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    x ⬝ᵥ (update s x e Y).m = x ⬝ᵥ s.m + radius s.R x * Y / (3 - e * Y) := by
  have ha := a_pos s.R hR x hx
  have h3 := three_sub_pos e Y he hY
  have hm : (update s x e Y).m =
      s.m + (Y * radius s.R x / (quadA s.R x * (3 - e * Y))) • dirU s.R x := rfl
  rw [hm, dotProduct_add, dotProduct_smul, smul_eq_mul]
  show x ⬝ᵥ s.m + Y * radius s.R x / (quadA s.R x * (3 - e * Y)) * quadA s.R x = _
  congr 1
  field_simp

theorem sgn0_pm (v : ℝ) : sgn0 v = 1 ∨ sgn0 v = -1 := by
  unfold sgn0
  split_ifs
  · left; rfl
  · right; rfl

theorem a_le_r {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (hx : eucNorm x ≤ 1) :
    quadA R x ≤ radius R x := by
  have hxx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hxx : x ⬝ᵥ x ≤ 1 := by
    have h1 : Real.sqrt (x ⬝ᵥ x) ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) hx
    rwa [Real.sq_sqrt hxx0] at h1
  have hcs : quadA R x ^ 2 ≤ (x ⬝ᵥ x) * (dirU R x ⬝ᵥ dirU R x) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (dirU R x)
    simpa [quadA, dotProduct, sq] using this
  have hr0 : 0 ≤ radius R x := Real.sqrt_nonneg _
  have huu0 : 0 ≤ dirU R x ⬝ᵥ dirU R x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [u_dot_u] at hcs huu0
  by_contra hc
  push Not at hc
  nlinarith

theorem key_step {d : ℕ} (z : Fin d → ℝ) (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (e : ℝ) (he : e = 1 ∨ e = -1) :
    Phi (update s x e (sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e)))).m
        (update s x e (sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e)))).R z -
      Phi s.m s.R z =
    radius s.R x / quadA s.R x *
      (phi (x ⬝ᵥ s.m + radius s.R x * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e)) /
            (3 - e * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e))))
          (3 * radius s.R x / (3 - e * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e))))
          (x ⬝ᵥ z) -
        phi (x ⬝ᵥ s.m) (radius s.R x) (x ⬝ᵥ z)) := by
  have hY := sgn0_pm (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e))
  have h : ∀ q r : ℝ, 3 / q * r = 3 * r / q := fun q r => by ring
  rw [eq32 s hR x hx z e _ he hY, xm_update s hR x hx e _ he hY,
    radius_update s hR x hx e _ he hY, h]

end CtxSearchTSRAux

namespace CtxSearchTSRAux

theorem lemma25 {d : ℕ} (z : Fin d → ℝ) (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ)
    (hx : eucNorm x ≤ 1) :
    (∑ b : Bool, searchLoss z x (price s x (signOf b))) / 2 ≤
      6 * (Phi s.m s.R z - (∑ b : Bool, Phi (step z s x b).m (step z s x b).R z) / 2) := by
  have h1 : signOf true = 1 := by simp [signOf]
  have hm1 : signOf false = -1 := by simp [signOf]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rcases eq_or_ne x 0 with rfl | hx0
  · have hu : dirU s.R 0 = 0 := by unfold dirU; simp
    have hr0 : radius s.R 0 = 0 := by unfold radius eucNorm; rw [hu]; simp
    have hmm : ∀ b, (step z s 0 b).m = s.m := fun b => by
      show s.m + _ • dirU s.R 0 = s.m
      rw [hu, smul_zero, add_zero]
    have hRR : ∀ b, (step z s 0 b).R = s.R := fun b => by
      show s.R + _ • Matrix.vecMulVec (dirU s.R 0) (dirU s.R 0) = s.R
      rw [hu]
      simp
    have hloss : ∀ b, searchLoss z 0 (price s 0 (signOf b)) = 0 := fun b => by
      unfold searchLoss price
      rw [hr0]
      simp
    rw [hloss, hloss, hmm, hmm, hRR, hRR]
    linarith
  · have ha := a_pos s.R hR x hx0
    have hr := r_pos s.R hR x hx0
    have kT := key_step z s hR x hx0 1 (Or.inl rfl)
    have kF := key_step z s hR x hx0 (-1) (Or.inr rfl)
    obtain ⟨c1, -, c3⟩ := core (x ⬝ᵥ s.m) (x ⬝ᵥ z) (radius s.R x) _ _ hr
      (sgn_cases (x ⬝ᵥ s.m) (x ⬝ᵥ z) (radius s.R x) hr)
    have hra : 1 ≤ radius s.R x / quadA s.R x := by
      rw [le_div_iff₀ ha, one_mul]
      exact a_le_r s.R x hx
    have eT : step z s x true = update s x 1
        (sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1))) := by
      unfold step feedback price
      rw [h1]
    have eF : step z s x false = update s x (-1)
        (sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1)))) := by
      unfold step feedback price
      rw [hm1]
    have lT : searchLoss z x (price s x (signOf true)) =
        |x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1)| := by rw [h1]; rfl
    have lF : searchLoss z x (price s x (signOf false)) =
        |x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1))| := by rw [hm1]; rfl
    rw [eT, eF, lT, lF]
    nlinarith [mul_le_mul_of_nonneg_right hra (by linarith : (0:ℝ) ≤
      phi (x ⬝ᵥ s.m) (radius s.R x) (x ⬝ᵥ z) -
        (phi (x ⬝ᵥ s.m + radius s.R x * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1)) /
              (3 - 1 * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1))))
            (3 * radius s.R x / (3 - 1 * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1))))
            (x ⬝ᵥ z) +
          phi (x ⬝ᵥ s.m + radius s.R x * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1))) /
              (3 - (-1) * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1)))))
            (3 * radius s.R x / (3 - (-1) * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1)))))
            (x ⬝ᵥ z)) / 2)]

end CtxSearchTSRAux

namespace CtxSearchTSRPD

theorem sym {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : Rᵀ = R := by
  have h := hR.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem mulVec_eq_vecMul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef)
    (x : Fin d → ℝ) : R *ᵥ x = x ᵥ* R := by
  have h := Matrix.mulVec_transpose R x
  rwa [sym R hR] at h

theorem outer_mulVec {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  simp

theorem cross {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ) :
    x ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (R *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← mulVec_eq_vecMul R hR, dotProduct_comm]

theorem expand {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ)
    (t : ℝ) :
    (v + t • x) ⬝ᵥ (R *ᵥ (v + t • x)) =
      v ⬝ᵥ (R *ᵥ v) + 2 * t * (v ⬝ᵥ (R *ᵥ x)) + t ^ 2 * (x ⬝ᵥ (R *ᵥ x)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    cross R hR x v]
  ring

theorem nonneg_qf {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (y : Fin d → ℝ) :
    0 ≤ y ⬝ᵥ (R *ᵥ y) := by
  have h := hR.posSemidef.dotProduct_mulVec_nonneg y
  simpa using h

theorem a_pos {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) : 0 < x ⬝ᵥ (R *ᵥ x) := by
  have h := hR.dotProduct_mulVec_pos hx
  simpa using h

theorem cs {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (v : Fin d → ℝ) :
    (v ⬝ᵥ (R *ᵥ x)) ^ 2 ≤ (v ⬝ᵥ (R *ᵥ v)) * (x ⬝ᵥ (R *ᵥ x)) := by
  have ha := a_pos R hR x hx
  have h := nonneg_qf R hR (v + (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) • x)
  rw [expand R hR] at h
  have e : v ⬝ᵥ (R *ᵥ v) + 2 * (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) * (v ⬝ᵥ (R *ᵥ x)) +
      (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) ^ 2 * (x ⬝ᵥ (R *ᵥ x)) =
      v ⬝ᵥ (R *ᵥ v) - (v ⬝ᵥ (R *ᵥ x)) ^ 2 / (x ⬝ᵥ (R *ᵥ x)) := by
    field_simp
    ring
  rw [e] at h
  exact (div_le_iff₀ ha).mp (by linarith)

theorem herm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (c : ℝ)
    (u : Fin d → ℝ) : (A - c • Matrix.vecMulVec u u).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, hA.eq]
  congr 1
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

theorem qf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u v : Fin d → ℝ) :
    v ⬝ᵥ ((A - c • Matrix.vecMulVec u u) *ᵥ v) = v ⬝ᵥ (A *ᵥ v) - c * (v ⬝ᵥ u) ^ 2 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, outer_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u v]
  ring

theorem psd {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) :
    (R - (x ⬝ᵥ (R *ᵥ x))⁻¹ • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x)).PosSemidef := by
  have ha := a_pos R hR x hx
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm R hR.1 _ _)
  intro v
  rw [star_trivial, qf, sub_nonneg, inv_mul_le_iff₀ ha]
  have := cs R hR x hx v
  linarith [mul_comm (v ⬝ᵥ (R *ᵥ v)) (x ⬝ᵥ (R *ᵥ x))]

theorem E4 {d : ℕ} (R V : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) :
    R - (4 * a)⁻¹ • V - (3 / 4 : ℝ) • R = (1 / 4 : ℝ) • (R - a⁻¹ • V) := by
  rw [mul_inv]
  module

theorem E6 {d : ℕ} (R V : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) :
    R - (4 * a)⁻¹ • V = (3 / 4 : ℝ) • R + (1 / 4 : ℝ) • (R - a⁻¹ • V) := by
  rw [mul_inv]
  module

theorem pd_minus {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) :
    (R - (4 * (x ⬝ᵥ (R *ᵥ x)))⁻¹ • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x)).PosDef := by
  rw [E6]
  exact (hR.smul (by norm_num)).add_posSemidef ((psd R hR x hx).smul (by norm_num))

theorem upd_minus {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (m : Fin d → ℝ) (e Y : ℝ) (hq : e * Y = -1) :
    (update ⟨m, R⟩ x e Y).R =
      R - (4 * (x ⬝ᵥ (R *ᵥ x)))⁻¹ • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x) := by
  have ha := a_pos R hR x hx
  show R + (e * Y / (x ⬝ᵥ (R *ᵥ x) * (3 - e * Y))) • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x) = _
  have hc : (-1 : ℝ) / (x ⬝ᵥ (R *ᵥ x) * (3 - -1)) = -(4 * (x ⬝ᵥ (R *ᵥ x)))⁻¹ := by
    field_simp
    norm_num
  rw [hq, hc, neg_smul, sub_eq_add_neg]

theorem upd_pd {d : ℕ} (s : State d) (x : Fin d → ℝ) (e Y : ℝ) (hR : s.R.PosDef)
    (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) : (update s x e Y).R.PosDef := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hu : dirU s.R 0 = 0 := by unfold dirU; simp
    have h : (update s 0 e Y).R = s.R := by
      show s.R + _ • Matrix.vecMulVec (dirU s.R 0) (dirU s.R 0) = s.R
      rw [hu]
      simp
    rw [h]
    exact hR
  · have ha := a_pos s.R hR x hx
    have hq : e * Y = 1 ∨ e * Y = -1 := by
      rcases he with rfl | rfl <;> rcases hY with rfl | rfl <;> norm_num
    rcases hq with hq | hq
    · have h : (update s x e Y).R = s.R + (1 / (x ⬝ᵥ (s.R *ᵥ x) * (3 - 1))) •
          Matrix.vecMulVec (s.R *ᵥ x) (s.R *ᵥ x) := by
        show s.R + (e * Y / (x ⬝ᵥ (s.R *ᵥ x) * (3 - e * Y))) •
          Matrix.vecMulVec (s.R *ᵥ x) (s.R *ᵥ x) = _
        rw [hq]
      rw [h]
      have hV : (Matrix.vecMulVec (s.R *ᵥ x) (s.R *ᵥ x)).PosSemidef := by
        have := Matrix.posSemidef_vecMulVec_self_star (s.R *ᵥ x)
        simpa using this
      have hc : (0 : ℝ) ≤ 1 / (x ⬝ᵥ (s.R *ᵥ x) * (3 - 1)) := by
        have : 0 < x ⬝ᵥ (s.R *ᵥ x) * (3 - 1) := by nlinarith
        positivity
      exact hR.add_posSemidef (hV.smul hc)
    · have h := upd_minus s.R hR x hx s.m e Y hq
      have h' : (update s x e Y).R =
          s.R - (4 * (x ⬝ᵥ (s.R *ᵥ x)))⁻¹ • Matrix.vecMulVec (s.R *ᵥ x) (s.R *ᵥ x) := h
      rw [h']
      exact pd_minus s.R hR x hx

theorem init_pd (d : ℕ) : (State.init d).R.PosDef := by
  show ((Real.sqrt (d : ℝ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => absurd (Subsingleton.elim x 0) hx)
    ext i
    exact i.elim0
  · exact Matrix.PosDef.one.smul (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)))

theorem signOf_pm (b : Bool) : signOf b = 1 ∨ signOf b = -1 := by
  cases b <;> simp [signOf]

theorem sgn0_pm (v : ℝ) : sgn0 v = 1 ∨ sgn0 v = -1 := by
  unfold sgn0
  split_ifs
  · left; rfl
  · right; rfl

end CtxSearchTSRPD

namespace CtxSearchTSRAux

theorem run_pd {d : ℕ} (z : Fin d → ℝ) (X : ContextStrategy d) (ε : ℕ → Bool) (t : ℕ) :
    (run z X ε t).R.PosDef := by
  induction t with
  | zero => exact CtxSearchTSRPD.init_pd d
  | succ t ih =>
    show (step z (run z X ε t) (X t (fun i => ε i.val)) (ε t)).R.PosDef
    exact CtxSearchTSRPD.upd_pd _ _ _ _ ih (CtxSearchTSRPD.signOf_pm _) (CtxSearchTSRPD.sgn0_pm _)

theorem run_congr {d : ℕ} (z : Fin d → ℝ) (X : ContextStrategy d) (ε ε' : ℕ → Bool) (t : ℕ)
    (h : ∀ i, i < t → ε i = ε' i) : run z X ε t = run z X ε' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : (fun i : Fin t => ε i.val) = (fun i : Fin t => ε' i.val) :=
      funext fun i => h i.val (Nat.lt_succ_of_lt i.isLt)
    show step z (run z X ε t) (X t (fun i => ε i.val)) (ε t) =
      step z (run z X ε' t) (X t (fun i => ε' i.val)) (ε' t)
    rw [h1, h2, h t (Nat.lt_succ_self t)]

/-- The round-`t` defect `ℓ_t − 6(Φ_t − Φ_{t+1})`. -/
noncomputable def D {d : ℕ} (z : Fin d → ℝ) (X : ContextStrategy d) (t : ℕ) (ε : ℕ → Bool) : ℝ :=
  roundLoss z X ε t - 6 * (Phi (run z X ε t).m (run z X ε t).R z -
    Phi (run z X ε (t + 1)).m (run z X ε (t + 1)).R z)

theorem D_upd {d : ℕ} (z : Fin d → ℝ) (X : ContextStrategy d) (t : ℕ) (ε : ℕ → Bool) (b : Bool) :
    D z X t (Function.update ε t b) =
      searchLoss z (X t (fun i => ε i.val))
          (price (run z X ε t) (X t (fun i => ε i.val)) (signOf b)) -
        6 * (Phi (run z X ε t).m (run z X ε t).R z -
          Phi (step z (run z X ε t) (X t (fun i => ε i.val)) b).m
            (step z (run z X ε t) (X t (fun i => ε i.val)) b).R z) := by
  have h1 : run z X (Function.update ε t b) t = run z X ε t :=
    run_congr z X _ _ t (fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) b ε)
  have h2 : (fun i : Fin t => Function.update ε t b i.val) = (fun i : Fin t => ε i.val) :=
    funext fun i => Function.update_of_ne (Nat.ne_of_lt i.isLt) b ε
  have h3 : Function.update ε t b t = b := Function.update_self t b ε
  have h4 : run z X (Function.update ε t b) (t + 1) =
      step z (run z X ε t) (X t (fun i => ε i.val)) b := by
    show step z (run z X (Function.update ε t b) t)
      (X t (fun i => Function.update ε t b i.val)) (Function.update ε t b t) = _
    rw [h1, h2, h3]
  unfold D roundLoss
  rw [h4, h1, h2, h3]

theorem D_pair {d : ℕ} (z : Fin d → ℝ) (X : ContextStrategy d)
    (hX : ∀ (t : ℕ) (h : Fin t → Bool), eucNorm (X t h) ≤ 1) (t : ℕ) (ε : ℕ → Bool) :
    D z X t (Function.update ε t true) + D z X t (Function.update ε t false) ≤ 0 := by
  have h := lemma25 z (run z X ε t) (run_pd z X ε t) (X t (fun i => ε i.val)) (hX t _)
  rw [Fintype.sum_bool, Fintype.sum_bool] at h
  rw [D_upd, D_upd]
  linarith

theorem ext_update {T : ℕ} (ε : Fin T → Bool) (t : Fin T) (b : Bool) :
    extendSigns (Function.update ε t b) = Function.update (extendSigns ε) t.val b := by
  funext i
  unfold extendSigns
  by_cases hi : i < T
  · rw [dif_pos hi]
    by_cases hit : i = t.val
    · subst hit
      simp
    · rw [Function.update_of_ne hit, dif_pos hi]
      have : (⟨i, hi⟩ : Fin T) ≠ t := fun h => hit (congrArg Fin.val h)
      rw [Function.update_of_ne this]
  · rw [dif_neg hi]
    have hit : i ≠ t.val := fun h => hi (h ▸ t.isLt)
    rw [Function.update_of_ne hit, dif_neg hi]

theorem flip_flip {T : ℕ} (t : Fin T) (ε : Fin T → Bool) :
    Function.update (Function.update ε t (!ε t)) t (!(Function.update ε t (!ε t)) t) = ε := by
  simp

def flipEquiv {T : ℕ} (t : Fin T) : (Fin T → Bool) ≃ (Fin T → Bool) where
  toFun ε := Function.update ε t (!ε t)
  invFun ε := Function.update ε t (!ε t)
  left_inv ε := flip_flip t ε
  right_inv ε := flip_flip t ε

theorem sum_D {d T : ℕ} (z : Fin d → ℝ) (X : ContextStrategy d)
    (hX : ∀ (t : ℕ) (h : Fin t → Bool), eucNorm (X t h) ≤ 1) (t : Fin T) :
    ∑ ε : Fin T → Bool, D z X t.val (extendSigns ε) ≤ 0 := by
  have h1 : ∑ ε : Fin T → Bool, D z X t.val (extendSigns (Function.update ε t (!ε t))) =
      ∑ ε : Fin T → Bool, D z X t.val (extendSigns ε) :=
    Equiv.sum_comp (flipEquiv t) (fun ε => D z X t.val (extendSigns ε))
  have h2 : ∀ ε : Fin T → Bool, D z X t.val (extendSigns ε) +
      D z X t.val (extendSigns (Function.update ε t (!ε t))) ≤ 0 := by
    intro ε
    have hp := D_pair z X hX t.val (extendSigns ε)
    rw [← ext_update, ← ext_update] at hp
    cases hb : ε t
    · have e1 : Function.update ε t false = ε := by rw [← hb]; exact Function.update_eq_self t ε
      rw [e1] at hp
      simp only [Bool.not_false]
      linarith
    · have e1 : Function.update ε t true = ε := by rw [← hb]; exact Function.update_eq_self t ε
      rw [e1] at hp
      simp only [Bool.not_true]
      linarith
  have h3 : ∑ ε : Fin T → Bool, (D z X t.val (extendSigns ε) +
      D z X t.val (extendSigns (Function.update ε t (!ε t)))) ≤ 0 :=
    Finset.sum_nonpos fun ε _ => h2 ε
  rw [Finset.sum_add_distrib, h1] at h3
  linarith

theorem Phi_nonneg {d : ℕ} (s : State d) (hR : s.R.PosDef) (z : Fin d → ℝ) :
    0 ≤ Phi s.m s.R z := by
  unfold Phi
  have h1 : 0 ≤ Matrix.trace s.R := hR.posSemidef.trace_nonneg
  have h2 := hR.inv.posSemidef.dotProduct_mulVec_nonneg (z - s.m)
  rw [star_trivial] at h2
  linarith

theorem Phi_init {d : ℕ} (z : Fin d → ℝ) (hz : eucNorm z ≤ 1) :
    Phi (State.init d).m (State.init d).R z ≤ 2 * Real.sqrt d := by
  have hzz0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hzz : z ⬝ᵥ z ≤ 1 := by
    have h1 : Real.sqrt (z ⬝ᵥ z) ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) hz
    rwa [Real.sq_sqrt hzz0] at h1
  show Matrix.trace ((Real.sqrt (d : ℝ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
    (z - 0) ⬝ᵥ (((Real.sqrt (d : ℝ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ (z - 0)) ≤ _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Matrix.trace, dotProduct]
  · have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hinv : ((Real.sqrt (d : ℝ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        Real.sqrt (d : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hs.ne',
        one_smul]
    have htr : Matrix.trace ((Real.sqrt (d : ℝ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        Real.sqrt d := by
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have : (d : ℝ) = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt (Nat.cast_nonneg d)).symm
      field_simp
      nlinarith
    rw [hinv, htr, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith

end CtxSearchTSRAux

theorem solution {d : ℕ} (z : Fin d → ℝ) (hz : eucNorm z ≤ 1) (X : ContextStrategy d)
    (hX : ∀ (t : ℕ) (h : Fin t → Bool), eucNorm (X t h) ≤ 1) (T : ℕ) :
    expectedTotalLoss z X T ≤ 12 * Real.sqrt d := by
  open CtxSearchTSRAux in
  have hloss : ∀ t : Fin T, ∑ ε : Fin T → Bool, roundLoss z X (extendSigns ε) t.val ≤
      ∑ ε : Fin T → Bool, 6 * (Phi (run z X (extendSigns ε) t.val).m
          (run z X (extendSigns ε) t.val).R z -
        Phi (run z X (extendSigns ε) (t.val + 1)).m (run z X (extendSigns ε) (t.val + 1)).R z) := by
    intro t
    have h := sum_D z X hX t
    unfold D at h
    rw [Finset.sum_sub_distrib] at h
    linarith
  have htel : ∀ ε : Fin T → Bool, ∑ t : Fin T, 6 * (Phi (run z X (extendSigns ε) t.val).m
          (run z X (extendSigns ε) t.val).R z -
        Phi (run z X (extendSigns ε) (t.val + 1)).m (run z X (extendSigns ε) (t.val + 1)).R z) ≤
      6 * (2 * Real.sqrt d) := by
    intro ε
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t => Phi (run z X (extendSigns ε) t).m
      (run z X (extendSigns ε) t).R z - Phi (run z X (extendSigns ε) (t + 1)).m
      (run z X (extendSigns ε) (t + 1)).R z) T, Finset.sum_range_sub']
    have h0 : Phi (run z X (extendSigns ε) 0).m (run z X (extendSigns ε) 0).R z ≤
        2 * Real.sqrt d := Phi_init z hz
    have hT := Phi_nonneg (run z X (extendSigns ε) T) (run_pd z X _ T) z
    linarith
  have hsum : ∑ ε : Fin T → Bool, ∑ t : Fin T, roundLoss z X (extendSigns ε) t.val ≤
      (2 : ℝ) ^ T * (6 * (2 * Real.sqrt d)) := by
    rw [Finset.sum_comm]
    calc ∑ t : Fin T, ∑ ε : Fin T → Bool, roundLoss z X (extendSigns ε) t.val
        ≤ ∑ t : Fin T, ∑ ε : Fin T → Bool, 6 * (Phi (run z X (extendSigns ε) t.val).m
          (run z X (extendSigns ε) t.val).R z -
          Phi (run z X (extendSigns ε) (t.val + 1)).m
            (run z X (extendSigns ε) (t.val + 1)).R z) :=
          Finset.sum_le_sum fun t _ => hloss t
      _ = ∑ ε : Fin T → Bool, ∑ t : Fin T, 6 * (Phi (run z X (extendSigns ε) t.val).m
          (run z X (extendSigns ε) t.val).R z -
          Phi (run z X (extendSigns ε) (t.val + 1)).m
            (run z X (extendSigns ε) (t.val + 1)).R z) := Finset.sum_comm
      _ ≤ ∑ _ε : Fin T → Bool, 6 * (2 * Real.sqrt d) := Finset.sum_le_sum fun ε _ => htel ε
      _ = (2 : ℝ) ^ T * (6 * (2 * Real.sqrt d)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
          push_cast
          ring
  unfold expectedTotalLoss
  have h2 : (0 : ℝ) < 2 ^ T := by positivity
  rw [inv_mul_le_iff₀ h2]
  linarith
