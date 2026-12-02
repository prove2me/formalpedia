-- Prove2me | solution 1 for SmoothedSimplex.Shadow.division_distance_angle
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:32:00.740103+00:00
-- url     : https://prove2.me/submissions/061f5c2c-83a2-44ba-9499-796ef6b02094

import Mathlib

set_option autoImplicit false
open scoped RealInnerProductSpace

theorem solution {d : ℕ} (x q ω : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (hs0 : 0 < s) (hs2 : s ≤ 2) (hq : ‖q‖ = 1) (hω : ‖ω‖ = 1)
    (ha : ⟪ω, x - s • q⟫ = 0) (hb : dist x (s • q) ≤ 4 * Real.sqrt 2) :
    dist x (s • q) * ⟪ω, q⟫ / (2 + 4 * Real.sqrt 2) ≤
      InnerProductGeometry.angle q x := by
  let z := x - s • q
  let c : ℝ := ⟪ω, q⟫
  let a : ℝ := ⟪q, x⟫
  have hM : 0 < 2 + 4 * Real.sqrt 2 := by positivity
  have hangle := InnerProductGeometry.angle_nonneg q x
  have hsin := InnerProductGeometry.sin_angle_nonneg q x
  change ‖z‖ * c / (2 + 4 * Real.sqrt 2) ≤ InnerProductGeometry.angle q x
  by_cases hc : c ≤ 0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hc) hM.le) hangle
  have hc0 : 0 ≤ c := (lt_of_not_ge hc).le
  have hqz : ⟪q, z⟫ = a - s := by
    simp [z, a, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hq]
  have hyz : ⟪q - c • ω, z⟫ = a - s := by
    rw [inner_sub_left, real_inner_smul_left, show ⟪ω, z⟫ = 0 from ha, hqz]
    ring
  have hyy : ⟪q - c • ω, q - c • ω⟫ = 1 - c^2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, hq, hω, real_inner_comm ω q]
    change 1^2 - 2 * (c * c) + (c * 1)^2 = 1 - c^2
    ring
  have hz2 : ‖z‖^2 = ‖x‖^2 - 2 * s * a + s^2 := by
    dsimp [z]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hq,
      Real.norm_eq_abs, abs_of_pos hs0, real_inner_comm q x]
    dsimp [a]
    ring
  have hcs := real_inner_mul_inner_self_le (q - c • ω) z
  rw [hyz, hyy, real_inner_self_eq_norm_sq] at hcs
  have hgram : (‖z‖ * c)^2 ≤ ‖x‖^2 - a^2 := by
    nlinarith [hz2]
  have hcs0 := real_inner_mul_inner_self_le q x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hq] at hcs0
  have hdet : 0 ≤ ‖x‖^2 - a * a := by dsimp [a]; nlinarith
  have hsine := InnerProductGeometry.sin_angle_mul_norm_mul_norm q x
  rw [hq, one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hq, one_pow, one_mul] at hsine
  have hgeom : ‖z‖ * c ≤ ‖x‖ * Real.sin (InnerProductGeometry.angle q x) := by
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hc0)
      (mul_nonneg (norm_nonneg _) hsin)).mp
    rw [mul_comm ‖x‖, hsine, Real.sq_sqrt hdet]
    simpa only [a, pow_two] using hgram
  have hnorm : ‖x‖ ≤ 2 + 4 * Real.sqrt 2 := by
    have ht := norm_add_le z (s • q)
    rw [show z + s • q = x from sub_add_cancel _ _, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs0, hq, mul_one] at ht
    change ‖z‖ ≤ 4 * Real.sqrt 2 at hb
    linarith
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ‖x‖ * Real.sin (InnerProductGeometry.angle q x) := hgeom
    _ ≤ (2 + 4 * Real.sqrt 2) * Real.sin (InnerProductGeometry.angle q x) :=
      mul_le_mul_of_nonneg_right hnorm hsin
    _ ≤ (2 + 4 * Real.sqrt 2) * InnerProductGeometry.angle q x :=
      mul_le_mul_of_nonneg_left (Real.sin_le hangle) hM.le
    _ = _ := mul_comm _ _
