-- Prove2me | solution 1 for OAI.NoiselessRegression.FiniteKernelLearner.cap_finite_to_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T19:39:56.372115+00:00
-- url     : https://prove2.me/submissions/c042e04c-fda9-46e3-86bf-1e4462aea14e

import Mathlib
import Definitions.hex_14.hex_c4.Def_ProjectionMoments
import Definitions.hex_c6.hex_d9.Def_OAI_Probability_GaussianRegression_Model
import Definitions.hex_af.hex_0d.Def_OAI_Probability_GaussianRegression_Nets__ProjectionMoments
import Definitions.hex_2d.hex_2d.Def_OAI_Probability_GaussianRegression_Gram__ProjectionMoments
import Definitions.hex_15.hex_f1.Def_OAI_Probability_GaussianRegression_ReplicaMoments__ProjectionMoments
import Definitions.hex_dd.hex_73.Def_OAI_Probability_GaussianRegression_Smoothing__ProjectionMoments
import Definitions.hex_4c.hex_f6.Def_OAI_Probability_GaussianRegression_Projection__ProjectionMoments
import Definitions.hex_94.hex_84.Def_OAI_Probability_GaussianRegression_Support__ProjectionMoments
import Definitions.hex_2f.hex_2b.Def_OAI_Probability_GaussianRegression_Blocks__ProjectionMoments
import Definitions.hex_b8.hex_1b.Def_OAI_Probability_GaussianRegression_Sphere__ProjectionMoments
import Definitions.hex_2b.hex_d9.Def_OAI_Probability_GaussianRegression_Stream__ProjectionMoments
import Definitions.hex_f6.hex_db.Def_OAI_Probability_GaussianRegression_Caps__ProjectionMoments
import Definitions.hex_bd.hex_56.Def_OAI_Probability_GaussianRegression_Execution__ProjectionMoments
import Definitions.hex_ba.hex_20.Def_OAI_Probability_GaussianRegression_Rotational__ProjectionMoments
import Definitions.hex_57.hex_1d.Def_OAI_Probability_ProjectionMoments_Graph
import Definitions.hex_6b.hex_32.Def_OAI_Probability_ProjectionMoments_Frames
import Definitions.hex_47.hex_b0.Def_OAI_Probability_ProjectionMoments_SphereDensity
import Definitions.hex_7d.hex_e1.Def_OAI_Probability_ProjectionMoments_FrameMoments
import Definitions.hex_fb.hex_c4.Def_OAI_Probability_ProjectionMoments_RieszPotential
import Definitions.hex_c8.hex_6f.Def_OAI_Probability_ProjectionMoments_Polar
import Definitions.hex_a5.hex_6f.Def_OAI_Probability_ProjectionMoments_BallMoments
import Definitions.hex_87.hex_f4.Def_OAI_Probability_ProjectionMoments_CapTests
import Definitions.hex_bc.hex_ba.Def_OAI_Probability_ProjectionMoments_CapDuality
import Definitions.hex_d2.hex_0d.Def_OAI_Probability_ProjectionMoments_WeightedCover
import Definitions.hex_10.hex_85.Def_OAI_Probability_ProjectionMoments_Stopping
import Definitions.hex_56.hex_1f.Def_OAI_Probability_ProjectionMoments_BorelRules
import Definitions.hex_8f.hex_f4.Def_OAI_Probability_ProjectionMoments_Kernels
import Definitions.hex_59.hex_64.Def_OAI_Probability_ProjectionMoments_Realization
import Definitions.hex_ad.hex_a0.Def_OAI_Probability_ProjectionMoments_StoppingKernel
import Definitions.hex_08.hex_5b.Def_OAI_Probability_ProjectionMoments_Seeded

open OAI OAI.NoiselessRegression OAI.NoiselessRegression.FiniteKernelLearner
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
universe u


theorem solution (C : ℝ) {d M : ℕ} (hd : 32 ≤ d)
    (hM : (M:ℝ) ≤ (d:ℝ)^2) (ε α : ℝ) (n : ℕ) (hε : 0 ≤ ε) :
    Real.exp (C*d)*(ε/2)^α*(Real.exp (C*d)*(2:ℝ)^((M:ℝ)/(d/16:ℕ)))^n ≤
      Real.exp ((C+32)*d*(1+n))*(ε/2)^α := by
  have hd' : (32:ℝ) ≤ d := by exact_mod_cast hd
  have hkN : d ≤ 32 * (d/16) := by omega
  have hk : (d:ℝ)/32 ≤ ((d/16:ℕ):ℝ) := by
    have : (d:ℝ) ≤ 32 * ((d/16:ℕ):ℝ) := by exact_mod_cast hkN
    linarith
  have hkpos : (0:ℝ) < ((d/16:ℕ):ℝ) := by linarith
  have hMk : (M:ℝ)/((d/16:ℕ):ℝ) ≤ 32*d := by
    rw [div_le_iff₀ hkpos]
    nlinarith
  have hM0 : 0 ≤ (M:ℝ)/((d/16:ℕ):ℝ) := by positivity
  have h2 : (2:ℝ)^((M:ℝ)/(d/16:ℕ)) ≤ Real.exp (32*d) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_lt_d9
    nlinarith
  have hA : 0 ≤ (ε/2)^α := Real.rpow_nonneg (by linarith) _
  have hB : Real.exp (C*d)*(2:ℝ)^((M:ℝ)/(d/16:ℕ)) ≤ Real.exp (C*d + 32*d) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hB0 : 0 ≤ Real.exp (C*d)*(2:ℝ)^((M:ℝ)/(d/16:ℕ)) := by positivity
  have hpow := pow_le_pow_left₀ hB0 hB n
  rw [← Real.exp_nat_mul] at hpow
  calc Real.exp (C*d)*(ε/2)^α*(Real.exp (C*d)*(2:ℝ)^((M:ℝ)/(d/16:ℕ)))^n
      ≤ Real.exp (C*d)*(ε/2)^α*Real.exp (n*(C*d+32*d)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Real.exp (C*d + n*(C*d+32*d) + 0)*(ε/2)^α := by
        rw [add_zero, Real.exp_add]; ring
    _ ≤ Real.exp ((C+32)*d*(1+n))*(ε/2)^α := by
        apply mul_le_mul_of_nonneg_right _ hA
        apply Real.exp_le_exp.mpr
        nlinarith

