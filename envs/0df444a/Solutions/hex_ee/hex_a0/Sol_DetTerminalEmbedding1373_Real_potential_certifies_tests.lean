-- Prove2me | solution 1 for DetTerminalEmbedding1373.Real.potential_certifies_tests
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:07:54.05822+00:00
-- url     : https://prove2.me/submissions/5f033cd1-2b80-4488-a6c1-566c547b672f

import Definitions.hex_b6.hex_54.Def_DetTerminalEmbedding1373_Real_potential

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace DetTerminalEmbedding1373.Real

private lemma signProjection_norm_sq {m d : ℕ} (hm : 0 < m)
    (σ : Fin m → Fin d → Bool) (v : E d) :
    ‖signProjection σ v‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : Fin d, v j * (if σ i j then (1 : ℝ) else -1)) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoord : (signProjection σ v) i =
      (Real.sqrt (m : ℝ))⁻¹ * ∑ j : Fin d, v j * (if σ i j then (1 : ℝ) else -1) := by
    let M : Matrix (Fin m) (Fin d) ℝ := fun a b => (if σ a b then (1 : ℝ) else -1) / Real.sqrt (m : ℝ)
    have hM : signProjection σ v = Matrix.toLpLin 2 2 M v := rfl
    rw [hM, Matrix.toLpLin_apply]
    simp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcoord, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hm_pos)]

private lemma quadratic_filled_eq {m d : ℕ} (hm : 0 < m)
    (v : E d) (hv : ‖v‖ = 1) (σ : Fin m → Fin d → Bool) (g : Fin m × Fin d → ℝ) :
    quadratic v (fillSigns (fun ij => some (σ ij.1 ij.2)) g) =
      ‖signProjection σ v‖ ^ 2 - 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv_sq : ∑ j : Fin d, (v j) ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  unfold quadratic fillSigns
  simp only [Finset.sum_sub_distrib, mul_sub]
  have hdiag : (m : ℝ)⁻¹ * ∑ _i : Fin m, ∑ j : Fin d,
      (v j) ^ 2 * (if σ _i j then (1 : ℝ) else -1) ^ 2 = 1 := by
    have hinner : ∀ i : Fin m, ∑ j : Fin d, (v j) ^ 2 * (if σ i j then (1 : ℝ) else -1) ^ 2 = 1 := by
      intro i
      have : ∀ j : Fin d, (v j) ^ 2 * (if σ i j then (1 : ℝ) else -1) ^ 2 = (v j) ^ 2 := by
        intro j; split_ifs <;> ring
      simp_rw [this]; exact hv_sq
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt hm_pos)
  rw [signProjection_norm_sq hm σ v, hdiag]

end DetTerminalEmbedding1373.Real

theorem solution {m d : ℕ} (v : DetTerminalEmbedding1373.Real.E d) (δ : ℝ)
    (hv : ‖v‖ = 1) (hδ : 0 < δ) (_hδone : δ ≤ 1)
    (σ : Fin m → Fin d → Bool)
    (hψ : DetTerminalEmbedding1373.Real.psi v δ (fun ij => some (σ ij.1 ij.2)) true +
      DetTerminalEmbedding1373.Real.psi v δ (fun ij => some (σ ij.1 ij.2)) false < 1) :
    |‖DetTerminalEmbedding1373.Real.signProjection σ v‖ ^ 2 - 1| < δ := by
  have hprob : IsProbabilityMeasure (DetTerminalEmbedding1373.Real.gaussianCoordinates m d) := by
    unfold DetTerminalEmbedding1373.Real.gaussianCoordinates; infer_instance
  have hm : 0 < m := by
    by_contra hm0
    have hmeq : m = 0 := by omega
    subst hmeq
    have hlam0 : DetTerminalEmbedding1373.Real.lambda 0 δ = 0 := by
      unfold DetTerminalEmbedding1373.Real.lambda; simp
    have h1 : DetTerminalEmbedding1373.Real.psi v δ (fun ij => some (σ ij.1 ij.2)) true = 1 := by
      unfold DetTerminalEmbedding1373.Real.psi
      simp [hlam0]
    have h2 : DetTerminalEmbedding1373.Real.psi v δ (fun ij => some (σ ij.1 ij.2)) false = 1 := by
      unfold DetTerminalEmbedding1373.Real.psi
      simp [hlam0]
    rw [h1, h2] at hψ
    have hge : (1 : ℝ≥0∞) ≤ 1 + 1 := le_self_add
    exact not_lt_of_ge hge hψ
  let Q : ℝ := ‖DetTerminalEmbedding1373.Real.signProjection σ v‖ ^ 2 - 1
  let lam : ℝ := DetTerminalEmbedding1373.Real.lambda m δ
  have hlam_pos : 0 < lam := by
    dsimp only [lam]; unfold DetTerminalEmbedding1373.Real.lambda
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hpsi_true : DetTerminalEmbedding1373.Real.psi v δ (fun ij => some (σ ij.1 ij.2)) true =
      ENNReal.ofReal (Real.exp (lam * (Q - δ))) := by
    unfold DetTerminalEmbedding1373.Real.psi
    simp_rw [DetTerminalEmbedding1373.Real.quadratic_filled_eq hm v hv σ]
    simp only [↓reduceIte, lintegral_const, measure_univ, mul_one]
    congr 2; dsimp only [lam, Q]; ring
  have hpsi_false : DetTerminalEmbedding1373.Real.psi v δ (fun ij => some (σ ij.1 ij.2)) false =
      ENNReal.ofReal (Real.exp (lam * (-Q - δ))) := by
    unfold DetTerminalEmbedding1373.Real.psi
    simp_rw [DetTerminalEmbedding1373.Real.quadratic_filled_eq hm v hv σ]
    simp only [Bool.false_eq_true, ↓reduceIte, lintegral_const, measure_univ, mul_one]
    congr 2; dsimp only [lam, Q]; ring
  rw [hpsi_true, hpsi_false] at hψ
  by_contra hge
  push Not at hge
  rcases le_abs.mp hge with h1 | h2
  · have hexp : (1 : ℝ) ≤ Real.exp (lam * (Q - δ)) :=
      Real.one_le_exp (mul_nonneg (le_of_lt hlam_pos) (by linarith))
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (lam * (Q - δ))) := by
      simpa using ENNReal.ofReal_le_ofReal hexp
    exact not_lt_of_ge (h1le.trans le_self_add) hψ
  · have hexp : (1 : ℝ) ≤ Real.exp (lam * (-Q - δ)) :=
      Real.one_le_exp (mul_nonneg (le_of_lt hlam_pos) (by linarith))
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (lam * (-Q - δ))) := by
      simpa using ENNReal.ofReal_le_ofReal hexp
    exact not_lt_of_ge (h1le.trans le_add_self) hψ
