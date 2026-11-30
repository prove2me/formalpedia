-- Prove2me | Theorems.hex_18.hex_cd.Thm_N4Code_linearWitness_w5
-- name    : N4Code.linearWitness_w5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:12.454351+00:00
-- url     : https://prove2.me/theorems/18cdb796-4d02-4719-8d49-a6ebdffafa82
-- title:
--   N4 Code: linear Witness w5
-- statement:
--   The witness has exactly `b` ones on the type-5 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3150-L3201
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3150-L3201

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearWitness_w5 {n3 n5 n6 : ℕ} {a b c : ℕ} (ha : a ≤ n3) (hb : b ≤ n5) :
    w_i (linearCode n3 n5 n6) 5 (linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c) = b := by sorry
