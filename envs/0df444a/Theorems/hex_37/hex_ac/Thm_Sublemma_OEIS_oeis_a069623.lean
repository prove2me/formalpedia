-- Prove2me | Theorems.hex_37.hex_ac.Thm_Sublemma_OEIS_oeis_a069623
-- name    : Sublemma.OEIS.oeis_a069623
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:17.379486+00:00
-- url     : https://prove2.me/theorems/37ac832f-9e25-5ac5-9f8c-f9488fed4a4a
-- title:
--   A069623: Number of perfect powers <= n.
-- statement:
--   # A069623: Number of perfect powers <= n.
--
--   Source: https://oeis.org/A069623
--   Credit: @bnb9001
--
--   The perfect powers are A001597: 1, 4, 8, 9, 16, 25, 27, ..., the numbers of the form b^k with
--   k >= 2 (1 = 1^2 is included). a(n) counts those in [1, n] (offset 1: 1, 1, 1, 2, 2, 2, 2, 3, 4).
--
--   Conjecture (Chayim Lowen, 2015): a(n) = O(sqrt(n)). Robert Israel notes that the conjecture is
--   true: the squares contribute sqrt(n) + O(1) and the higher powers fewer than n^(1/3) log_2(n).
-- source:
--   https://oeis.org/A069623

import Mathlib
import Definitions.hex_f5.hex_ca.Def_Sublemma_Rem_oeis_a069623

set_option autoImplicit false

open Problem
open Filter Asymptotics
open Classical

namespace Sublemma.OEIS
theorem oeis_a069623 : (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => Real.sqrt n) := by sorry
end Sublemma.OEIS
