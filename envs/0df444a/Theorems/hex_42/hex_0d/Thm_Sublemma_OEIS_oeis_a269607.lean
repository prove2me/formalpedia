-- Prove2me | Theorems.hex_42.hex_0d.Thm_Sublemma_OEIS_oeis_a269607
-- name    : Sublemma.OEIS.oeis_a269607
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:59.905065+00:00
-- url     : https://prove2.me/theorems/420d4302-4022-50dd-8e22-b0088e2ed76f
-- title:
--   Sublemma.OEIS.oeis_a269607
-- statement:
--   Sublemma.OEIS.oeis_a269607
-- source:
--   https://oeis.org/A269607

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_91.hex_ec.Def_Sublemma_Rem_oeis_a269607

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a269607 :
    ((1 - X) ^ 5 * mk a = 2 * X * (4 + 11 * X - 4 * X ^ 2 + X ^ 3)) ∧
    (∀ n : ℕ, 5 < n →
      a n = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) -
        5 * a (n - 4) + a (n - 5)) := by sorry
end Sublemma.OEIS
