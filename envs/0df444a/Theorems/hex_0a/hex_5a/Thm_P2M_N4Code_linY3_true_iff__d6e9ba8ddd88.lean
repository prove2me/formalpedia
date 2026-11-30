-- Prove2me | Theorems.hex_0a.hex_5a.Thm_P2M_N4Code_linY3_true_iff__d6e9ba8ddd88
-- name    : P2M_N4Code_linY3_true_iff__d6e9ba8ddd88
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:47.821595+00:00
-- url     : https://prove2.me/theorems/0a5a0949-0228-429f-9840-e3286e9fb692
-- title:
--   P2 M N4 Code lin Y3 true iff  d6e9ba8ddd88: P2 M N4 Code lin Y3 true iff  d6e9ba8ddd88
-- statement:
--   Y3 at the first column with `y t = true`: the weight form (eq. cli7),
--   with the range condition `2d ≥ n3+n5` that makes the sums consistent.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2866-L2970
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2866-L2970

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem P2M_N4Code_linY3_true_iff__d6e9ba8ddd88 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (hn3 : 0 < n3) (hpar : Even (n5 + n6)) (ht : y ⟨0, by omega⟩ = true)
    (hd : dCode (linearCode n3 n5 n6) y = d) (_hge : 2 * d ≥ n3 + n5) (hn56 : n5 ≤ n6) :
    linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ↔
      w_i (linearCode n3 n5 n6) 3 y = d - (n5 + n6) / 2 ∧
      w_i (linearCode n3 n5 n6) 6 y = (n5 + n6) / 2 - w_i (linearCode n3 n5 n6) 5 y ∧
        2 * w_i (linearCode n3 n5 n6) 5 y ≥ 2 * d - n3 - n6 ∧
        2 * w_i (linearCode n3 n5 n6) 5 y ≤ n3 + 2 * n5 + n6 - 2 * d := by sorry

alias «N4Code».«linY3_true_iff'» := P2M_N4Code_linY3_true_iff__d6e9ba8ddd88
