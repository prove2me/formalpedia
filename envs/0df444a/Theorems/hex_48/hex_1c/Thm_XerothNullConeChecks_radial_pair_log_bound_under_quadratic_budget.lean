-- Prove2me | Theorems.hex_48.hex_1c.Thm_XerothNullConeChecks_radial_pair_log_bound_under_quadratic_budget
-- name    : XerothNullConeChecks.radial_pair_log_bound_under_quadratic_budget
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-29T00:50:05.866861+00:00
-- url     : https://prove2.me/theorems/481c8dc8-49a4-5bd2-a506-60310c8c3619
-- title:
--   A quadratic radial cutoff budget bounds the null-cone graviton-pair logarithm
-- statement:
--   For positive dimensionless area s and positive radial mode count N, if N squared is at most D times s, then the truncated scaled negative imaginary pair amplitude in equation (4.33) is at most 1 + (log D + log s)/2. D is fixed when interpreting the large-area logarithmic coefficient. This is a finite-sum bound. An upper bound on N squared over s is a separate physical model hypothesis.
-- source:
--   Follow-up to V. Chandrasekaran, arXiv:2611.34924v1, Section 4.4, Eq. (4.33), https://arxiv.org/html/2611.34924v1#S4.E33. The cutoff comparison is an additional estimate for that sum.

import Mathlib

open scoped BigOperators

theorem XerothNullConeChecks.radial_pair_log_bound_under_quadratic_budget (N : ℕ) (s D : ℝ) (hN : 0 < N) (hs : 0 < s)
    (budget : (N : ℝ)^2 ≤ D*s) :
    (∑ k ∈ Finset.Icc 1 N, (s / 2) * Real.sin (2 * (k : ℝ) / s) / (k : ℝ)^2)
      ≤ 1 + (Real.log D + Real.log s) / 2 := by sorry
