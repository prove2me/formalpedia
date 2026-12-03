-- Prove2me | Theorems.hex_0c.hex_cb.Thm_LL_CritZeroGrid1201_em64_error
-- name    : LL_CritZeroGrid1201.em64_error
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-03T00:41:54.167638+00:00
-- url     : https://prove2.me/theorems/0ccb4fb0-0050-52a3-987f-fcbe1e1cb96a
-- title:
--   Uniform Euler–Maclaurin remainder on the critical line at low height
-- statement:
--   For every character modulo 13 and every critical-line point of absolute height at most 7/8, the 64-term Euler–Maclaurin approximation differs from the L-value by at most 1/1000.
-- source:
--   https://prove2.me/theorems/dcdafa87-6b2a-50e2-a12d-4b6f18ade464 and https://prove2.me/theorems/efec3c91-2351-5be1-b423-5065b7a5bc08

import Definitions.hex_9a.hex_46.Def_LL_CritZeroGrid1201_EMApprox

namespace LL_CritZeroGrid1201

theorem em64_error (χ : DirichletCharacter ℂ 13) (s : ℂ) (hr : s.re = 1 / 2) (hi : |s.im| ≤ 7 / 8) :
    ‖DirichletCharacter.LFunction χ s - gridEM χ s‖ ≤ 1 / 1000 := by sorry

end LL_CritZeroGrid1201
