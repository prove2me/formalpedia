-- Prove2me | solution 1 for QPurityAmp.Choi.eq_S23
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:39:11.40393+00:00
-- url     : https://prove2.me/submissions/758c18ad-8750-4f6d-9ebf-13e3d78de242

import Mathlib
import Definitions.hex_2a.hex_9f.Def_QPurityAmp_Choi_OptimalChoi
noncomputable section

open scoped Matrix
open QPurityAmp.Choi

lemma qpa_s23_idem {d : ℕ} (psi : EuclideanSpace ℂ (Fin d)) (hpsi : ‖psi‖ = 1) :
    pureProj psi * pureProj psi = pureProj psi := by
  have h1 : star (WithLp.ofLp psi) ⬝ᵥ WithLp.ofLp psi = 1 := by
    have h := EuclideanSpace.inner_eq_star_dotProduct psi psi
    rw [inner_self_eq_norm_sq_to_K, hpsi] at h
    norm_num at h
    rw [h, dotProduct_comm]
  unfold pureProj
  rw [Matrix.vecMulVec_mul_vecMulVec, h1, one_smul]

theorem solution {d : ℕ} [NeZero d] (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (psi : EuclideanSpace ℂ (Fin d)) (hpsi : ‖psi‖ = 1) :
    IsUnit (QPurityAmp.Choi.depol d lam (QPurityAmp.Choi.pureProj psi)) ∧
      QPurityAmp.Choi.pureProj psi =
        ((lam * (d * (1 - lam) + lam) / ((d : ℝ) ^ 2 * (1 - lam)) : ℝ) : ℂ) •
            (-(QPurityAmp.Choi.depol d lam (QPurityAmp.Choi.pureProj psi))⁻¹) +
          (((d + lam / (1 - lam)) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  set P := pureProj psi with hP
  have hPP : P * P = P := qpa_s23_idem psi hpsi
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set a : ℝ := lam / d with ha
  set c : ℝ := 1 - lam + lam / d with hc
  have ha0 : 0 < a := div_pos h0 hd
  have hc0 : 0 < c := by have := div_pos h0 hd; linarith
  have hdc : (d : ℝ) - d * lam + lam ≠ 0 := by
    have : (d : ℝ) * c = d - d * lam + lam := by rw [hc]; field_simp
    rw [← this]; positivity
  set M : Matrix (Fin d) (Fin d) ℂ := ((1 / a : ℝ) : ℂ) • 1 + ((1 / c - 1 / a : ℝ) : ℂ) • P
    with hM
  have hmul : depol d lam P * M = 1 := by
    have key : (1 - lam) * (1 / a) + (1 - lam) * (1 / c - 1 / a) + lam / d * (1 / c - 1 / a)
        = 0 := by
      rw [← ha]; field_simp; rw [hc, ha]; field_simp; ring
    have key2 : lam / d * (1 / a) = 1 := by rw [← ha]; field_simp
    unfold depol
    rw [hM]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hPP, smul_smul]
    have e : ((((1 - lam) * (1 / a) + (1 - lam) * (1 / c - 1 / a) + lam / d * (1 / c - 1 / a)
        : ℝ)) : ℂ) • P + (((lam / d * (1 / a) : ℝ)) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      rw [key, key2]; simp
    refine Eq.trans ?_ e
    push_cast
    module
  have hinv : (depol d lam P)⁻¹ = M := Matrix.inv_eq_right_inv hmul
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul), ?_⟩
  rw [hinv, hM]
  have k1 : lam * (d * (1 - lam) + lam) / ((d : ℝ) ^ 2 * (1 - lam)) * (1 / c - 1 / a) = -1 := by
    have : (1 - lam) ≠ 0 := by linarith
    have hd0 : (d : ℝ) ≠ 0 := hd.ne'
    have hc' : 1 / c = d / (d - d * lam + lam) := by rw [hc]; field_simp
    have ha' : 1 / a = d / lam := by rw [ha]; field_simp
    have hD : (d : ℝ) * (1 - lam) + lam = d - d * lam + lam := by ring
    rw [hc', ha', hD]
    generalize hDe : (d : ℝ) - d * lam + lam = D at hdc ⊢
    field_simp
    linear_combination hDe
  have k2 : -(lam * (d * (1 - lam) + lam) / ((d : ℝ) ^ 2 * (1 - lam)) * (1 / a))
      + (d + lam / (1 - lam)) / d = 0 := by
    have : (1 - lam) ≠ 0 := by linarith
    rw [ha]; field_simp; ring
  have e : P = (((-(lam * (d * (1 - lam) + lam) / ((d : ℝ) ^ 2 * (1 - lam)) * (1 / c - 1 / a)))
      : ℝ) : ℂ) • P + (((-(lam * (d * (1 - lam) + lam) / ((d : ℝ) ^ 2 * (1 - lam)) * (1 / a))
      + (d + lam / (1 - lam)) / d : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [k1, k2]; simp
  conv_lhs => rw [e]
  push_cast
  module
