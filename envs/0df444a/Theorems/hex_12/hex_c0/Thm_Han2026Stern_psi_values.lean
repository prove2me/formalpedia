-- Prove2me | Theorems.hex_12.hex_c0.Thm_Han2026Stern_psi_values
-- name    : Han2026Stern.psi_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:20:07.866783+00:00
-- url     : https://prove2.me/theorems/12c06f57-002b-5566-bf07-a72019e9f494
-- title:
--   The first 13 coefficients of Psi are 1, -1, 0, 2, -2, -1, 3, -2, -1, 5, -4, -3, 7
-- statement:
--   psi(0..12) = 1, -1, 0, 2, -2, -1, 3, -2, -1, 5, -4, -3, 7, as listed after equation (psi).
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Subsection 3.1, first terms of Psi

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem psi_values :
    (List.range 13).map psi = [1, -1, 0, 2, -2, -1, 3, -2, -1, 5, -4, -3, 7] := by
  sorry

end Han2026Stern
