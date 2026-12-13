-- Prove2me | Theorems.hex_11.hex_fe.Thm_Yao2026CycleCounts_prop21_mean
-- name    : Yao2026CycleCounts.prop21_mean
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:22.199827+00:00
-- url     : https://prove2.me/theorems/11fef4bf-7763-5216-8b71-182ae7e0cbb0
-- title:
--   Proposition 2.1: lambda_N = lambda + 2 c zeta(alpha) N^(alpha-1) + O(1/N)
-- statement:
--   For c > 0 and 0 < alpha < 1, |lambda_N - lambda - 2 c zeta(alpha) N^(alpha-1)| <= C/N for a constant C.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 2, Proposition 2.1

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem prop21_mean {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      |meanDegree (n + 1) c α - lam c α
          - 2 * c * (riemannZeta (α : ℂ)).re * ((n : ℝ) + 1) ^ (α - 1)| ≤ C / ((n : ℝ) + 1) := by
  sorry

end Yao2026CycleCounts
