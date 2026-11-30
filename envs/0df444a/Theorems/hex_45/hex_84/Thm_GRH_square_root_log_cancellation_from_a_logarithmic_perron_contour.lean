-- Prove2me | Theorems.hex_45.hex_84.Thm_GRH_square_root_log_cancellation_from_a_logarithmic_perron_contour
-- name    : GRH.square_root_log_cancellation_from_a_logarithmic_perron_contour
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T11:09:15.504412+00:00
-- url     : https://prove2.me/theorems/4584f20e-640c-4785-be28-545645129b25
-- title:
--   Square-root logarithmic cancellation from a logarithmic Perron contour
-- statement:
--   Fix q. A bounded-coefficient Dirichlet series with a differentiable continuation to the logarithmic region down to 1−d/log(q(|t|+2)), of size at most C sqrt(q(|t|+2)), has partial sums of size at most K(N+1) exp(−c sqrt(1+log(N+1))).
-- source:
--   Fixed-modulus classical estimates for the Masullo Riemann hypothesis specialization and its centered Möbius bilinear target. The analytic route uses truncated Perron inversion and the classical logarithmic zero-free region. Cauchy integration on a finite rectangle and the moving-line truncation estimate. The rectangle identity uses the classical parametrisation from the accepted Titchmarsh contour proof.

import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

theorem GRH.square_root_log_cancellation_from_a_logarithmic_perron_contour (q : ℕ) (hq : 1 ≤ q) (a : ℕ → ℂ) (G : ℂ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (heq : ∀ s : ℂ, 1 < s.re → G s = LSeries a s)
    (d C : ℝ) (hd : 0 < d) (hd8 : d ≤ 1/8) (hC : 0 ≤ C)
    (hc : ∀ s : ℂ, 1 - d / Real.log ((q:ℝ) * (|s.im|+2)) ≤ s.re → s.re ≤ 2 →
      DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ C * Real.sqrt ((q:ℝ) * (|s.im|+2))) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      Real.exp (c * Real.sqrt (1 + Real.log (N+1))) * ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤
        K * ((N:ℝ)+1) := by sorry
