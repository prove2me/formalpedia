-- Prove2me | Theorems.hex_37.hex_22.Thm_SquareMaximality_sub_neg_of_matching_penalties
-- name    : SquareMaximality.sub_neg_of_matching_penalties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:20.713001+00:00
-- url     : https://prove2.me/theorems/37221130-2f48-56e8-b4c6-b82c3016057e
-- title:
--   Square Maximality: sub neg of matching penalties
-- statement:
--   Difference form of `lt_of_matching_penalties`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L38-L41
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L38-L41

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}

theorem SquareMaximality.sub_neg_of_matching_penalties
    (hab : a - b ≤ -κ * d) (hbc : b - c < κ * d) :
    a - c < 0 := by sorry
