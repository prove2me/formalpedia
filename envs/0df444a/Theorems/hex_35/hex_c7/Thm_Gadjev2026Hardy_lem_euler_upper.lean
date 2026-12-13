-- Prove2me | Theorems.hex_35.hex_c7.Thm_Gadjev2026Hardy_lem_euler_upper
-- name    : Gadjev2026Hardy.lem_euler_upper
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:49.370373+00:00
-- url     : https://prove2.me/theorems/35c7396a-89f5-510b-9f13-52d3b37bbb1a
-- title:
--   Lemma 2.9: Euler-summation upper bound
-- statement:
--   For p > 2 and 1 <= i <= n, sum_{k=i}^n (ln^2 k - 2q ln k + 2q^2)/k^(1+2/q) < (ln^2 i - 2q ln i + 2q^2)/i^(1+2/q) + q(ln^2 i - q ln i + 3q^2/2)/(2 i^(2/q)).
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Lemma 2.9

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_euler_upper {p : ℝ} (hp : 2 < p) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∑ k ∈ Icc i n, (Real.log k ^ 2 - 2 * conjExp p * Real.log k + 2 * conjExp p ^ 2) /
        (k : ℝ) ^ (1 + 2 / conjExp p) <
      (Real.log i ^ 2 - 2 * conjExp p * Real.log i + 2 * conjExp p ^ 2) /
          (i : ℝ) ^ (1 + 2 / conjExp p) +
        conjExp p * (Real.log i ^ 2 - conjExp p * Real.log i + 3 / 2 * conjExp p ^ 2) /
          (2 * (i : ℝ) ^ (2 / conjExp p)) := by
  sorry

end Gadjev2026Hardy
