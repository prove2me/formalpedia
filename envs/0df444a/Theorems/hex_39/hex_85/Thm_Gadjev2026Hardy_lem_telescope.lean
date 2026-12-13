-- Prove2me | Theorems.hex_39.hex_85.Thm_Gadjev2026Hardy_lem_telescope
-- name    : Gadjev2026Hardy.lem_telescope
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:22.758393+00:00
-- url     : https://prove2.me/theorems/3985f77d-8263-585d-91e3-4b31685effaf
-- title:
--   Lemma 2.7: the telescoping bound
-- statement:
--   For p > 2 and 1 <= i <= n, sum_{k=i}^n k^(-1-1/q) (1 - 1/(p k^(1/q)))^(p/q) <= q (i^(-1/q) - (n+1)^(-1/q)).
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Lemma 2.7

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_telescope {p : ℝ} (hp : 2 < p) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∑ k ∈ Icc i n,
        1 / (k : ℝ) ^ (1 + 1 / conjExp p) * (1 - 1 / (p * (k : ℝ) ^ (1 / conjExp p))) ^ (p / conjExp p) ≤
      conjExp p * (1 / (i : ℝ) ^ (1 / conjExp p) - 1 / ((n : ℝ) + 1) ^ (1 / conjExp p)) := by
  sorry

end Gadjev2026Hardy
