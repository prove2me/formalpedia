-- Prove2me | Theorems.hex_1b.hex_50.Thm_Aird2026_lower_recovery_eq
-- name    : Aird2026.lower_recovery_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:27:06.853085+00:00
-- url     : https://prove2.me/theorems/1b50e171-40f9-5ebc-b1ee-dfb710d820e2
-- title:
--   Equation (9): E_12(-b) L(b) E_12(-b) L(b)^{-1} E_12(b) = E_21
-- statement:
--   For every unit b of Z_m, with L(b) = [[b, 0], [1, 1]]: E_12(-b) L(b) E_12(-b) L(b)^{-1} E_12(b) = E_21.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Section 3, equation (9)

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem lower_recovery_eq (m : ℕ) (b : (ZMod m)ˣ) :
    elem 2 m 0 1 (-(b : ZMod m)) * lowL m b * elem 2 m 0 1 (-(b : ZMod m)) * (lowL m b)⁻¹ *
      elem 2 m 0 1 (b : ZMod m) = elem 2 m 1 0 1 := by
  sorry

end Aird2026
