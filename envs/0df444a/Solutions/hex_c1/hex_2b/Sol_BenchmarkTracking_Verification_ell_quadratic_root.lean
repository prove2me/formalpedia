-- Prove2me | solution 1 for BenchmarkTracking.Verification.ell_quadratic_root
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:23:23.572857+00:00
-- url     : https://prove2.me/submissions/15c80e3e-c772-4c18-8157-459b7c2e9230

import Mathlib
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model

open Set Matrix
open scoped Matrix

namespace BenchmarkTracking.Verification

private theorem mu_covInv_dot {d : ℕ} (M : Params d) (v : Fin d → ℝ) :
    M.mu ⬝ᵥ (M.covInv *ᵥ v) = (M.sigma⁻¹ *ᵥ M.mu) ⬝ᵥ (M.sigma⁻¹ *ᵥ v) := by
  unfold Params.covInv
  rw [Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  rw [← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]

private theorem mu_covInv_sigma {d : ℕ} (M : Params d) (hdet : M.sigma.det ≠ 0) (v : Fin d → ℝ) :
    M.mu ⬝ᵥ (M.covInv *ᵥ (M.sigma *ᵥ v)) = (M.sigma⁻¹ *ᵥ M.mu) ⬝ᵥ v := by
  rw [mu_covInv_dot, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

private theorem dot_self_pos_of_ne {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) : 0 < a ⬝ᵥ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  unfold dotProduct
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private theorem alpha_sq {d : ℕ} (M : Params d) :
    M.alpha ^ 2 = (M.sigma⁻¹ *ᵥ M.mu) ⬝ᵥ (M.sigma⁻¹ *ᵥ M.mu) := by
  unfold Params.alpha
  rw [Real.sq_sqrt, mu_covInv_dot]
  rw [mu_covInv_dot]
  unfold dotProduct
  exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)

private theorem alpha_pos {d : ℕ} (M : Params d) (hM : M.Standing) : 0 < M.alpha := by
  obtain ⟨-, hdet, hmu, -⟩ := hM
  unfold Params.alpha
  apply Real.sqrt_pos.mpr
  rw [mu_covInv_dot]
  apply dot_self_pos_of_ne
  intro h0
  apply hmu
  have : M.sigma *ᵥ (M.sigma⁻¹ *ᵥ M.mu) = M.mu := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  rw [← this, h0, Matrix.mulVec_zero]

private theorem abs_dot_le {d : ℕ} (a g : Fin d → ℝ) (hg : g ⬝ᵥ g = 1) :
    |a ⬝ᵥ g| ≤ Real.sqrt (a ⬝ᵥ a) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a g
  have h1 : a ⬝ᵥ a = ∑ i, a i ^ 2 := by unfold dotProduct; simp [sq]
  have h2 : g ⬝ᵥ g = ∑ i, g i ^ 2 := by unfold dotProduct; simp [sq]
  rw [h1]
  rw [h2] at hg
  rw [hg, mul_one] at this
  exact this

private theorem abs_rho1_le_one {d : ℕ} (M : Params d) (hM : M.Standing) : |M.rho1| ≤ 1 := by
  have hα := alpha_pos M hM
  obtain ⟨-, hdet, -, -, -, hg, -⟩ := hM
  unfold Params.rho1
  rw [mu_covInv_sigma M hdet, abs_div, abs_of_pos hα, div_le_one hα]
  have := abs_dot_le (M.sigma⁻¹ *ᵥ M.mu) M.gamma hg
  unfold Params.alpha
  rwa [mu_covInv_dot]

private theorem abs_rho2_le_one {d : ℕ} (M : Params d) (hM : M.Standing) : |M.rho2| ≤ 1 := by
  have hα := alpha_pos M hM
  obtain ⟨-, hdet, -, -, -, -, hg, -⟩ := hM
  unfold Params.rho2
  rw [mu_covInv_sigma M hdet, abs_div, abs_of_pos hα, div_le_one hα]
  have := abs_dot_le (M.sigma⁻¹ *ᵥ M.mu) M.eta hg
  unfold Params.alpha
  rwa [mu_covInv_dot]

private theorem ell_props {d : ℕ} (M : Params d) (hα : 0 < M.alpha) (hZ : M.kappa2 < M.muZ) (ρ : ℝ)
    (hρ : M.muZ < ρ) :
    M.alpha ^ 2 / 2 * M.ell ρ ^ 2 + (ρ - M.kappa2 - M.alpha ^ 2 / 2) * M.ell ρ + M.muZ - ρ = 0 ∧
      0 < M.ell ρ ∧ M.ell ρ < 1 := by
  set a := M.alpha with ha
  set b := ρ - M.kappa2 - a ^ 2 / 2 with hb
  have ha2 : 0 < a ^ 2 := by positivity
  have hD : 0 ≤ b ^ 2 + 2 * a ^ 2 * (ρ - M.muZ) := by nlinarith
  set s := Real.sqrt (b ^ 2 + 2 * a ^ 2 * (ρ - M.muZ)) with hs
  have hs2 : s ^ 2 = b ^ 2 + 2 * a ^ 2 * (ρ - M.muZ) := Real.sq_sqrt hD
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hell : M.ell ρ = (-b + s) / a ^ 2 := rfl
  have hsb : b < s := by
    by_contra h; push_neg at h
    nlinarith [mul_pos ha2 (sub_pos.mpr hρ)]
  have hab : 0 < a ^ 2 + b := by rw [hb]; nlinarith
  have hs1 : s < a ^ 2 + b := by
    by_contra h; push_neg at h
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hell]; field_simp; nlinarith
  · rw [hell]; apply div_pos _ ha2; linarith
  · rw [hell, div_lt_one ha2]; linarith

end BenchmarkTracking.Verification

open BenchmarkTracking.Verification

theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (hZ : M.kappa2 < M.muZ)
    (ρ : ℝ) (hρ : M.muZ < ρ) :
    M.alpha ^ 2 / 2 * M.ell ρ ^ 2 + (ρ - M.kappa2 - M.alpha ^ 2 / 2) * M.ell ρ + M.muZ - ρ = 0 ∧
      0 < M.ell ρ ∧ M.ell ρ < 1 :=
  ell_props M (alpha_pos M hM) hZ ρ hρ
