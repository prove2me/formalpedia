-- Prove2me | solution 1 for RiskyBenefitCost.NthDegree.display_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:47.847233+00:00
-- url     : https://prove2.me/submissions/120024a2-1eb4-46a3-99ca-8fc34c6f0ce5

import Mathlib
import Definitions.hex_1d.hex_0a.Def_RiskyBenefitCost_NthDegree_Model

open RiskyBenefitCost.NthDegree

theorem solution (N : ℕ) (hN : 1 ≤ N) (U : ℝ → ℝ) (hU : ContDiff ℝ (N + 1) U)
    (x0 z0 X φ : ℝ) :
    HasDerivAt (fun φ : ℝ => (-1 : ℝ) ^ N * φ ^ N * iteratedDeriv N U (φ * (X - x0) + z0))
      (φ ^ (N - 1) *
        (φ * (X - x0) * (-1 : ℝ) ^ (N + 2) * iteratedDeriv (N + 1) U (φ * (X - x0) + z0)
          - N * (-1 : ℝ) ^ (N + 1) * iteratedDeriv N U (φ * (X - x0) + z0))) φ := by
  have hw : HasDerivAt (fun t : ℝ => t * (X - x0) + z0) (X - x0) φ := by
    simpa only [one_mul] using ((hasDerivAt_id' φ).mul_const (X - x0)).add_const z0
  have hD : HasDerivAt (iteratedDeriv N U)
      (iteratedDeriv (N + 1) U (φ * (X - x0) + z0)) (φ * (X - x0) + z0) := by
    rw [iteratedDeriv_succ]
    exact (hU.differentiable_iteratedDeriv' N _).hasDerivAt
  have hp := (hasDerivAt_pow N φ).const_mul ((-1 : ℝ) ^ N)
  refine (hp.mul (hD.comp φ hw)).congr_deriv ?_
  simp only [Function.comp_apply]
  cases N with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    ring
