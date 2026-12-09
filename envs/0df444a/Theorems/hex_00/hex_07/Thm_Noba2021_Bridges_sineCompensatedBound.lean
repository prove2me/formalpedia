-- Prove2me | Theorems.hex_00.hex_07.Thm_Noba2021_Bridges_sineCompensatedBound
-- name    : Noba2021.Bridges.sineCompensatedBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:45:32.644583+00:00
-- url     : https://prove2.me/theorems/0007e1bc-6f38-5cc5-bbad-61d91094f060
-- title:
--   Compensated sine quadratic bound
-- statement:
--   For arguments of magnitude at most one, the sine minus its linear part has magnitude at most one sixth of the squared argument.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
set_option autoImplicit false

theorem Noba2021.Bridges.sineCompensatedBound (z : ℝ) (hz : |z| ≤ 1) : |Real.sin z - z| ≤ z^2/6 := by sorry
