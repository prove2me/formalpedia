-- Prove2me | Theorems.hex_21.hex_72.Thm_Han2026Stern_psi_spec
-- name    : Han2026Stern.psi_spec
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:18:16.023754+00:00
-- url     : https://prove2.me/theorems/2172a919-d85f-564a-a7d5-25427ee2236f
-- title:
--   Equation (psi): 1/G(x) = 1 - x - x^2 + 2 x^3 Psi(x)
-- statement:
--   The inverse of G(x) = S(x)/x in Z[[x]] equals 1 - x - x^2 + 2 x^3 Psi(x). In particular every coefficient of 1/G from x^3 on is even, so psi is exactly Psi.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Equation (psi), Subsection 3.1

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem psi_spec :
    PowerSeries.invOfUnit G 1 =
      1 - PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 * PowerSeries.mk psi := by
  sorry

end Han2026Stern
