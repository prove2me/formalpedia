-- Prove2me | Theorems.hex_42.hex_76.Thm_Gadjev2026Hardy_one_le_dConst
-- name    : Gadjev2026Hardy.one_le_dConst
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:50.587226+00:00
-- url     : https://prove2.me/theorems/42762912-36a1-52b9-9217-7ae8620f6745
-- title:
--   d_n(p) >= 1
-- statement:
--   For p >= 1 and n >= 1, d_n(p) >= 1.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Definition of d_n(p)

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem one_le_dConst {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ dConst p n := by
  sorry

end Gadjev2026Hardy
