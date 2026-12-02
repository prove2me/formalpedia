-- Prove2me | Theorems.hex_00.hex_11.Thm_SquareMaximality_lt_of_matching_penalties_left
-- name    : SquareMaximality.lt_of_matching_penalties_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:20.792059+00:00
-- url     : https://prove2.me/theorems/00115613-1393-58e4-b92c-deabfd67d371
-- title:
--   Square Maximality: lt of matching penalties left
-- statement:
--   The symmetric strict variant, useful if strictness comes from the first bound.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L44-L47
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L44-L47

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}

theorem SquareMaximality.lt_of_matching_penalties_left
    (hab : a - b < -κ * d) (hbc : b - c ≤ κ * d) :
    a < c := by sorry
