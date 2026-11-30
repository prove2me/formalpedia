-- Prove2me | Theorems.hex_22.hex_73.Thm_N4Code_linAlpha3_pos_at_m
-- name    : N4Code.linAlpha3_pos_at_m
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:50.296672+00:00
-- url     : https://prove2.me/theorems/227325f8-a4ae-4aa8-a818-f85f2878d2d0
-- title:
--   N4 Code: lin Alpha3 pos at m
-- statement:
--   In the strict case `n3 > n5+1`, `α³(m) > 0` (the paper's
--   `Y3((n−1)/2, 1)` witness at `d = m−1`): the weight-fixed subfilter with
--   `w3 = m−k`, `w5 = 0`, `w6 = k` is nonempty.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5531-L5608
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5531-L5608

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linAlpha3_pos_at_m {n3 n5 n6 k m : ℕ} (hn3 : 0 < n3)
    (_hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hn56 : n5 ≤ n6) (_hn53 : n5 ≤ n3) (hgt : n5 + 1 < n3) :
    0 < linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ m := by sorry
