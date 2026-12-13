-- Prove2me | Theorems.hex_3c.hex_35.Thm_Gadjev2026Hardy_lem_euler_lower
-- name    : Gadjev2026Hardy.lem_euler_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:35.743275+00:00
-- url     : https://prove2.me/theorems/3c35f71e-966a-5749-a88a-e6afa3c203b3
-- title:
--   Lemma 2.8: Euler-summation lower bound
-- statement:
--   For p > 2 and 1 <= i <= n, sum_{k=i}^n (ln^2 k - 2q ln k + 2q^2)/k^(1+1/q) > q(ln^2 i + 2q^2)/i^(1/q) + (ln^2 i - 2q ln i + 2q^2)/(2 i^(1+1/q)) - q(ln^2 n + 2q^2)/n^(1/q).
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Lemma 2.8

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_euler_lower {p : ℝ} (hp : 2 < p) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    conjExp p * (Real.log i ^ 2 + 2 * conjExp p ^ 2) / (i : ℝ) ^ (1 / conjExp p) +
        (Real.log i ^ 2 - 2 * conjExp p * Real.log i + 2 * conjExp p ^ 2) /
          (2 * (i : ℝ) ^ (1 + 1 / conjExp p)) -
        conjExp p * (Real.log n ^ 2 + 2 * conjExp p ^ 2) / (n : ℝ) ^ (1 / conjExp p) <
      ∑ k ∈ Icc i n, (Real.log k ^ 2 - 2 * conjExp p * Real.log k + 2 * conjExp p ^ 2) /
        (k : ℝ) ^ (1 + 1 / conjExp p) := by
  sorry

end Gadjev2026Hardy
