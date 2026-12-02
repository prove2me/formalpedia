-- Prove2me | Theorems.hex_04.hex_f2.Thm_SquareMaximality_nat_lt_of_log_lt
-- name    : SquareMaximality.nat_lt_of_log_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:20.778352+00:00
-- url     : https://prove2.me/theorems/04f26e82-6d0f-544e-81af-ed09d4ed152e
-- title:
--   Square Maximality: nat lt of log lt
-- statement:
--   A strict logarithmic comparison of positive natural numbers reflects `<`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L71-L79
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L71-L79

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.nat_lt_of_log_lt {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hlog : Real.log (m : ℝ) < Real.log (n : ℝ)) :
    m < n := by sorry
