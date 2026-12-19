-- Prove2me | Theorems.hex_31.hex_d2.Thm_Gadjev2026Hardy_thm_upper
-- name    : Gadjev2026Hardy.thm_upper
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:21.92284+00:00
-- url     : https://prove2.me/theorems/31d27383-e1a1-5e6d-b21f-43e79f8c005e
-- title:
--   Theorem 1.2(i), upper estimate: d_n(p) <= q^p - c2/ln^2 n
-- statement:
--   For p > 2 there is c2 > 0 such that d_n(p) <= q^p - c2/ln^2 n for every n >= 2.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Theorem 1.2(i)

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem thm_upper {p : ℝ} (hp : 2 < p) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
      dConst p n ≤ conjExp p ^ p - c₂ / Real.log n ^ 2 := by
  sorry

end Gadjev2026Hardy
