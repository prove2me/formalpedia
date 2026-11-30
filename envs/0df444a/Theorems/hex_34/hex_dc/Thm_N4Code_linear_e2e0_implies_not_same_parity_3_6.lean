-- Prove2me | Theorems.hex_34.hex_dc.Thm_N4Code_linear_e2e0_implies_not_same_parity_3_6
-- name    : N4Code.linear_e2e0_implies_not_same_parity_3_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:03.759781+00:00
-- url     : https://prove2.me/theorems/34dce59f-2b88-5d8e-b7c2-39104c1cf1dc
-- title:
--   N4 Code: linear e2e0 implies not same parity 3 6
-- statement:
--   d1 + 1 = d3 forces n3 and n6 to have different parity.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3053-L3076
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3053-L3076

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_e2e0_implies_not_same_parity_3_6 {n3 n5 n6 : ℕ}
    (y : Word (n3 + n5 + n6))
    (h : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 =
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) :
    ¬ (Even n3 ↔ Even n6) := by sorry
