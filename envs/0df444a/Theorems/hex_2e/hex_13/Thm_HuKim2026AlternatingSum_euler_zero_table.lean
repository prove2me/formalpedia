-- Prove2me | Theorems.hex_2e.hex_13.Thm_HuKim2026AlternatingSum_euler_zero_table
-- name    : HuKim2026AlternatingSum.euler_zero_table
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:52:08.623585+00:00
-- url     : https://prove2.me/theorems/2e137969-3ba0-576d-b028-902946e20fe0
-- title:
--   Section 2: the table E_r(0) for r = 0, ..., 6
-- statement:
--   E_0(0), ..., E_6(0) are 1, -1/2, 0, 1/4, 0, -1/2, 0.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 2, table

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem euler_zero_table :
    (euler 0).eval 0 = 1 ∧ (euler 1).eval 0 = -1 / 2 ∧ (euler 2).eval 0 = 0 ∧
      (euler 3).eval 0 = 1 / 4 ∧ (euler 4).eval 0 = 0 ∧ (euler 5).eval 0 = -1 / 2 ∧
      (euler 6).eval 0 = 0 := by
  sorry

end HuKim2026AlternatingSum
