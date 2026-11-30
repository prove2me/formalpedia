-- Prove2me | Theorems.hex_2d.hex_07.Thm_LCAntiConc_gaussian_seed_even_degree
-- name    : LCAntiConc.gaussian_seed_even_degree
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T09:05:50.48516+00:00
-- url     : https://prove2.me/theorems/2d073a06-359b-57ab-aa77-86068f7d369d
-- title:
--   Gaussian univariate majorant: normalized even polynomial seed
-- statement:
--   For every a > 0 and nonnegative integer k, there exists an even real polynomial P of degree at most 2k with P(0)=1 and integral of P(t)^2 exp(-a t^2) over the real line at most 2 sqrt(pi)/sqrt(a(2k+1)). This is the Gaussian seed estimate (C.1) with an explicit constant, writing the even degree as 2k. The weighted square evaluation and derivative estimates are separate steps in the proof of the univariate majorant.
-- source:
--   Stefan Tiegel, Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions, §C.1, Eq. (C.1), manuscript p. 47 (PDF p. 49), Gaussian case; see the parent lemma at https://prove2.me/theorems/39e58224-b9c6-42b9-bb52-0d4c502a40be. Hermite conventions and coefficients: https://dlmf.nist.gov/18.3 and https://dlmf.nist.gov/18.5.E13.

import Mathlib

namespace LCAntiConc

open MeasureTheory

theorem gaussian_seed_even_degree (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * k ∧ P.eval 0 = 1 ∧
      (∀ x : ℝ, P.eval (-x) = P.eval x) ∧
      (∫ x : ℝ, P.eval x ^ 2 * Real.exp (-a * x ^ 2)) ≤
        2 * Real.sqrt Real.pi / Real.sqrt (a * (2 * (k : ℝ) + 1)) := by sorry

end LCAntiConc
