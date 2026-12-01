-- Prove2me | Theorems.hex_2f.hex_11.Thm_HodgeChi_ventana_es_oeis_A005581
-- name    : HodgeChi.ventana_es_oeis_A005581
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:53.039582+00:00
-- url     : https://prove2.me/theorems/2f1109f6-4ddf-53bd-a66c-3e5443765791
-- title:
--   Hodge Chi: ventana es oeis A005581
-- statement:
--   La ventana de Noether–Lefschetz (×6, sin división) es EXACTAMENTE OEIS
--       A005581(d−3) (×6), para TODO entero d — sube H-oeis-A005581 de
--       "verificado con sympy externo, d=4..200" a kernel-verificado, para
--       todo d, sin excepción.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L364-L366
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L364-L366

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.ventana_es_oeis_A005581 (d : Int) :
    (d - 1) * (d - 2) * (d - 3) - 6 * (d - 3) = (d - 4) * (d - 3) * (d + 1) := by sorry
