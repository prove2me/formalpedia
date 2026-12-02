-- Prove2me | Theorems.hex_03.hex_13.Thm_SquareMaximality_lt_of_matching_penalties
-- name    : SquareMaximality.lt_of_matching_penalties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:22.177046+00:00
-- url     : https://prove2.me/theorems/03134346-e138-5238-8132-5607d881b919
-- title:
--   Square Maximality: lt of matching penalties
-- statement:
--   If the second of two matching bounds is strict, so is their conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L32-L35
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L32-L35

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}

theorem SquareMaximality.lt_of_matching_penalties
    (hab : a - b ≤ -κ * d) (hbc : b - c < κ * d) :
    a < c := by sorry
