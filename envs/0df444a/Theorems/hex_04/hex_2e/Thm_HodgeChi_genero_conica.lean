-- Prove2me | Theorems.hex_04.hex_2e.Thm_HodgeChi_genero_conica
-- name    : HodgeChi.genero_conica
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:24.626071+00:00
-- url     : https://prove2.me/theorems/042e0b70-c3f7-5212-8f14-7c0bcd6db3d9
-- title:
--   Hodge Chi: genero conica
-- statement:
--   Géneros clásicos: cónica (d=2) g=0; cúbica (d=3) g=1 (elíptica); cuártica g=3;
--       quíntica g=6.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L124-L124
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L124-L124

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.genero_conica : pg 1 1 = 0 := by sorry
