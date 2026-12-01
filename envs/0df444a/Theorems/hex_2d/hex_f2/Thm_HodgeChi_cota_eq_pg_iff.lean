-- Prove2me | Theorems.hex_2d.hex_f2.Thm_HodgeChi_cota_eq_pg_iff
-- name    : HodgeChi.cota_eq_pg_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:50.337046+00:00
-- url     : https://prove2.me/theorems/2df28c20-54d9-537e-8e3f-366c6acc011b
-- title:
--   Hodge Chi: cota eq pg iff
-- statement:
--   CARACTERIZACIÓN COMPLETA: la cota d−3 iguala a p_g EXACTAMENTE en d=3,4
--       (m=2,3) — el "hallazgo estructural" de H-noether-lefschetz, ahora un
--       teorema, no una observación en un rango finito.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L342-L348
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L342-L348

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.cota_eq_pg_iff (m : ℕ) (hm : 2 ≤ m) : m - 2 = pg m 2 ↔ m = 2 ∨ m = 3 := by sorry
