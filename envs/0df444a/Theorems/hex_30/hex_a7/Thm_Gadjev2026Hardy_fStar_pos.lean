-- Prove2me | Theorems.hex_30.hex_a7.Thm_Gadjev2026Hardy_fStar_pos
-- name    : Gadjev2026Hardy.fStar_pos
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:45.036247+00:00
-- url     : https://prove2.me/theorems/30a7a0ed-5f2d-55a0-a664-688c81c6b9c6
-- title:
--   f* > 0 on [1, b)
-- statement:
--   For p > 2, b > 1, alpha the root for b and 1 <= x < b, f*(x) > 0.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Remark 2.3

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem fStar_pos {p b α x : ℝ} (hp : 2 < p) (hb : 1 < b) (hα : IsAlphaRoot p b α)
    (hx1 : 1 ≤ x) (hxb : x < b) : 0 < fStar p α x := by
  sorry

end Gadjev2026Hardy
