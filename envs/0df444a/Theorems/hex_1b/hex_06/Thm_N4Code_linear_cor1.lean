-- Prove2me | Theorems.hex_1b.hex_06.Thm_N4Code_linear_cor1
-- name    : N4Code.linear_cor1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:53.368925+00:00
-- url     : https://prove2.me/theorems/1b06370f-8895-5064-a949-6d607987f35a
-- title:
--   N4 Code: linear cor1
-- statement:
--   Corollary `cor:linear1` (Corollary 13): C(n3−2,n5,n6+2) strictly beats C(n3,n5,n6).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6585-L6826
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6585-L6826

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_cor1 (n3 n5 n6 : ℕ) (hn3 : n3 ≥ 2) :
    let n := n3 + n5 + n6
    let C : Code n := linearCode n3 n5 n6
    let C' : Code n :=
      cast (congrArg Code (by omega : (n3 - 2) + n5 + (n6 + 2) = n))
        (linearCode (n3 - 2) n5 (n6 + 2))
    ((SameParity n3 (n5 + 1) n6 ∧ n3 ≥ n6 + 3 ∧ n5 ≥ n6 - 1) ∨
      (SameParity n3 n5 (n6 + 1) ∧ n3 ≥ n6 + 4 ∧ n5 ≥ n6 + 1)) →
      UniversalStrictBetter C' C := by sorry
