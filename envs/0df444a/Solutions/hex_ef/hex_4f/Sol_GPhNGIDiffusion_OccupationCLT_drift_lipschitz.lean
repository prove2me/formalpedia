-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.drift_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:46:05.782422+00:00
-- url     : https://prove2.me/submissions/6edeaeb1-f8c5-4967-8fbe-9350031d1bf8

import Mathlib
import Theorems.hex_5c.hex_9e.Thm_GPhNGIDiffusion_OccupationCLT_eq_3_4
import Theorems.hex_64.hex_6b.Thm_GPhNGIDiffusion_OccupationCLT_eq_3_8_3_9

open Matrix
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.LipWork

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma mat_Q_apply (M : Model d) (y : E d) :
    mat M.Q y = eDot y • mat (M.R - M.α • 1) M.pE := by
  have h1 : (Matrix.vecMulVec M.p fun _ => (1:ℝ)) *ᵥ (WithLp.ofLp y) = (∑ j, y j) • M.p := by
    ext k; simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.sum_mul, mul_comm]
  ext i
  simp only [mat, Model.Q, Matrix.ofLp_toEuclideanCLM, ← Matrix.mulVec_mulVec, h1,
    Matrix.mulVec_smul, Model.pE, eDot, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]

lemma eDot_sub (x y : E d) : eDot (x - y) = eDot x - eDot y := by
  simp [eDot, Finset.sum_sub_distrib]

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

theorem drift_lipschitz (M : Model d) :
    LipschitzWith M.Cop.toNNReal M.g ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, LipschitzWith M.Cop.toNNReal (M.gEps ε) := by
  have hC : ((M.Cop.toNNReal : ℝ≥0) : ℝ) = M.Cop := Real.coe_toNNReal _ (Cop_nonneg M)
  constructor
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hC, dist_eq_norm, dist_eq_norm]
    set v0 := mat (M.R - M.α • 1) M.pE
    have heq : M.g x - M.g y = -(mat M.R (x - y)) + (max (eDot x) 0 - max (eDot y) 0) • v0 := by
      simp only [Model.g, map_sub, sub_smul, v0]; abel
    rw [heq]
    have h1 : ‖(max (eDot x) 0 - max (eDot y) 0) • v0‖ ≤ ‖mat M.Q‖ * ‖x - y‖ := by
      calc ‖(max (eDot x) 0 - max (eDot y) 0) • v0‖
          = |max (eDot x) 0 - max (eDot y) 0| * ‖v0‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |eDot x - eDot y| * ‖v0‖ :=
            mul_le_mul_of_nonneg_right (abs_max_sub_max_le_abs (eDot x) (eDot y) 0) (norm_nonneg _)
        _ = ‖mat M.Q (x - y)‖ := by
            rw [mat_Q_apply, eDot_sub, norm_smul, Real.norm_eq_abs]
        _ ≤ ‖mat M.Q‖ * ‖x - y‖ := (mat M.Q).le_opNorm _
    calc ‖-(mat M.R (x - y)) + (max (eDot x) 0 - max (eDot y) 0) • v0‖
        ≤ ‖mat M.R (x - y)‖ + ‖(max (eDot x) 0 - max (eDot y) 0) • v0‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_neg]
      _ ≤ ‖mat M.R‖ * ‖x - y‖ + ‖mat M.Q‖ * ‖x - y‖ := by
          gcongr; exact (mat M.R).le_opNorm _
      _ = M.Cop * ‖x - y‖ := by unfold Model.Cop; ring
  · intro ε hε
    have h4 := eq_3_4 M ε hε
    have h8 := eq_3_8_3_9 M
    refine lipschitzWith_of_nnnorm_fderiv_le (fun x => (h4.2.2.2.2 x).differentiableAt) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, hC]
    exact h8.1 ε hε x

end GPhNGIDiffusion.OccupationCLT.LipWork

open GPhNGIDiffusion.OccupationCLT in
theorem solution {d : ℕ} (M : Model d) :
    LipschitzWith M.Cop.toNNReal M.g ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, LipschitzWith M.Cop.toNNReal (M.gEps ε) :=
  GPhNGIDiffusion.OccupationCLT.LipWork.drift_lipschitz M
