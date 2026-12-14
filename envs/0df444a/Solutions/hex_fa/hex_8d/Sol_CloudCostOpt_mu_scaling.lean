-- Prove2me | solution 1 for CloudCostOpt.mu_scaling
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:48.035425+00:00
-- url     : https://prove2.me/submissions/8f301b23-d089-49bf-99ce-d62f68d62b81

import Mathlib
import Definitions.hex_67.hex_60.Def_CloudCostOpt_mu
import Definitions.hex_49.hex_1a.Def_CloudCostOpt_Standing

open CloudCostOpt
open scoped NNReal ENNReal

theorem solution (S : System) (hS : Standing S) (sel : Selection S)
    (lam : Fin S.I → ℝ≥0) (hlam : ∀ i, 0 < lam i) (θ : ℝ≥0) (j : Fin S.J) :
    mu S sel (θ • lam) j = (θ : ℝ≥0∞) * mu S sel lam j := by
  have hr (i : Fin S.I) (s l : ℕ) :
      rateX S sel (θ • lam) i s l = θ * rateX S sel lam i s l := by
    induction s generalizing l with
    | zero => simp only [rateX, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
    | succ s ih =>
      simp only [rateX, ih, mul_ite, mul_zero, mul_add, mul_left_comm]
  rw [mu, mu, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  simp only [hr, ENNReal.coe_mul, mul_ite, mul_zero]
