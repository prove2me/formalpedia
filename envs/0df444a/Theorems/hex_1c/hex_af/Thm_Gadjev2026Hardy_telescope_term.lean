-- Prove2me | Theorems.hex_1c.hex_af.Thm_Gadjev2026Hardy_telescope_term
-- name    : Gadjev2026Hardy.telescope_term
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:10.157974+00:00
-- url     : https://prove2.me/theorems/1caf8caf-7174-51c6-b9db-17d136d172dc
-- title:
--   One term of Lemma 2.7
-- statement:
--   For p > 2 and k >= 1, k^(-1-1/q) (1 - 1/(p k^(1/q)))^(p/q) <= q (k^(-1/q) - (k+1)^(-1/q)).
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Lemma 2.7, proof

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem telescope_term {p : ℝ} (hp : 2 < p) {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) ^ (1 + 1 / conjExp p) * (1 - 1 / (p * (k : ℝ) ^ (1 / conjExp p))) ^ (p / conjExp p) ≤
      conjExp p * (1 / (k : ℝ) ^ (1 / conjExp p) - 1 / ((k : ℝ) + 1) ^ (1 / conjExp p)) := by
  sorry

end Gadjev2026Hardy
