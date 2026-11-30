-- Prove2me | Theorems.hex_1d.hex_fa.Thm_N4Code_linear_count_words
-- name    : N4Code.linear_count_words
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:09.302917+00:00
-- url     : https://prove2.me/theorems/1dfaa4ef-8ec7-5fe8-866b-1f3c2a74de14
-- title:
--   N4 Code: linear count words
-- statement:
--   Number of words with `y t₀ = true` and prescribed per-type weights.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2279-L2579
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2279-L2579

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_count_words (n3 n5 n6 k3 k5 k6 : ℕ) (hn3 : 0 < n3) (hk3 : 1 ≤ k3) :
    (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      y ⟨0, by omega⟩ = true ∧
      w_i (linearCode n3 n5 n6) 3 y = k3 ∧
      w_i (linearCode n3 n5 n6) 5 y = k5 ∧
      w_i (linearCode n3 n5 n6) 6 y = k6).card =
    Nat.choose (n3 - 1) (k3 - 1) * Nat.choose n5 k5 * Nat.choose n6 k6 := by sorry
