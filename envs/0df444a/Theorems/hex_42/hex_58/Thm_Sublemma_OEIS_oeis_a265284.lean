-- Prove2me | Theorems.hex_42.hex_58.Thm_Sublemma_OEIS_oeis_a265284
-- name    : Sublemma.OEIS.oeis_a265284
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:35:06.256958+00:00
-- url     : https://prove2.me/theorems/425834b9-afa4-59af-b946-4cc4ccdf124b
-- title:
--   OEIS A265284
-- statement:
--   # OEIS A265284
--
--   Robert Price counts all black cells from generation zero through generation n
--   of elementary cellular automaton Rule 94, starting with one black cell.
--   Colin Barker conjectured three closed formulas, a recurrence and a generating
--   function in 2015 and 2019.
--
--   Source: https://oeis.org/A265284
--   Formalization: @ecirak42.
-- source:
--   https://oeis.org/A265284

import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_2e.hex_87.Def_Sublemma_Rem_oeis_a265284

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a265284 :
    (∀ n : Nat, 0 < n → 4*a n = 2*(n:Int)^2 + 12*n - (-1)^n + 1) ∧
    (∀ n : Nat, 1 < n → Even n → 2*a n = (n:Int)^2 + 6*n) ∧
    (∀ n : Nat, Odd n → 2*a n = (n:Int)^2 + 6*n + 1) ∧
    (∀ n : Nat, 4 < n → a n = 2*a (n-1) - 2*a (n-3) + a (n-4)) ∧
    (∀ n : Nat, productCoeff n = numeratorCoeff n) := by sorry
end Sublemma.OEIS
