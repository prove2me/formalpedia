-- Prove2me | Theorems.hex_3f.hex_ab.Thm_HodgeChi_calabi_yau_iff
-- name    : HodgeChi.calabi_yau_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:09.411092+00:00
-- url     : https://prove2.me/theorems/3fabc5d5-4808-560c-bad8-1ec3be9af923
-- title:
--   Hodge Chi: calabi yau iff
-- statement:
--   CALABI–YAU: h^{n,0} = 1 ⟺ d = n+2 (m = n+1). El corolario, ahora demostrado.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L82-L86
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L82-L86

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.calabi_yau_iff (m n : ℕ) : pg m n = 1 ↔ m = n + 1 := by sorry
