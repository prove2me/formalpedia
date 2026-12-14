-- Prove2me | Theorems.hex_19.hex_00.Thm_Stein2026BC_bcN_eq
-- name    : Stein2026BC.bcN_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:57.105894+00:00
-- url     : https://prove2.me/theorems/19003c1e-4947-5d87-930b-f0a9fb481a63
-- title:
--   Theorem 1 in decision-tree form
-- statement:
--   For N >= 2 and probabilities p, the decision tree of Theorem 1 gives (1/N)(1 + p_k - (sum over j != k of p_j)/(N-1)).
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Theorem 1

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem bcN_eq {N : ℕ} (hN : 2 ≤ N) (p : Fin N → ℝ) (k : Fin N) :
    bcN p k = (1 / (N : ℝ)) * (1 + p k - (∑ j ∈ univ.erase k, p j) / ((N : ℝ) - 1)) := by
  sorry

end Stein2026BC
