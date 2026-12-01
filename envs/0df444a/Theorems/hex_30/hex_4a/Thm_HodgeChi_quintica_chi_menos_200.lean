-- Prove2me | Theorems.hex_30.hex_4a.Thm_HodgeChi_quintica_chi_menos_200
-- name    : HodgeChi.quintica_chi_menos_200
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:01.300442+00:00
-- url     : https://prove2.me/theorems/304a6730-75ba-5e6a-929f-365eada5b8c7
-- title:
--   Hodge Chi: quintica chi menos 200
-- statement:
--   La quíntica 3-fold (d=5, n=3): χ = −200, de la fórmula.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L37-L38
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L37-L38

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.quintica_chi_menos_200 :
    (10 * 5 - 10 * 5 ^ 2 + 5 * 5 ^ 3 - 5 ^ 4 : ℤ) = -200 := by sorry
