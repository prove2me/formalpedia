-- Prove2me | Theorems.hex_31.hex_20.Thm_Sublemma_OEIS_oeis_a183634
-- name    : Sublemma.OEIS.oeis_a183634
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:04.252053+00:00
-- url     : https://prove2.me/theorems/312036b9-6e38-5584-b968-69eb3c7265b7
-- title:
--   A183634: Number of (n+1) X 2 0..3 arrays with every 2 x 2 subblock summing to 6
-- statement:
--   # A183634: Number of (n+1) X 2 0..3 arrays with every 2 x 2 subblock summing to 6
--
--   Source: https://oeis.org/A183634
--   Credit: @ivillar
--
--   Status: known result: the entry records that Colin Barker's formulas below were proved by
--   Christian Krause (Jun 20 2026).
--
--   R. H. Hardin's sequence (offset 1, data 44, 136, 452, 1576, 5684, ...). An array is a map
--   x : Fin (n+1) → Fin 2 → Fin 4 (row i, column j, value in 0..3); its 2 X 2 subblocks are formed by
--   rows i, i+1, and the four entries of each must sum to 6.
--
--   Formulas of the entry (Colin Barker, Feb 27 2018):
--   a(n) = 10*a(n-1) - 35*a(n-2) + 50*a(n-3) - 24*a(n-4) (stated for n ≥ 5, all indices at least the
--   offset 1, over ℤ);
--   G.f.: 4*x*(11 - 76*x + 158*x^2 - 96*x^3) / ((1 - x)*(1 - 2*x)*(1 - 3*x)*(1 - 4*x)) (of
--   Sum_{n ≥ 1} a(n) x^n, as a power series over ℚ);
--   a(n) = 2 + 2^(2+n) + 2*3^(1+n) + 4^(1+n) (n ≥ 1).
-- source:
--   https://oeis.org/A183634

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Sublemma_Rem_oeis_a183634

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a183634 :
    (∀ n : ℕ, 5 ≤ n →
      (a n : ℤ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → a n = 2 + 2 ^ (2 + n) + 2 * 3 ^ (1 + n) + 4 ^ (1 + n)) := by sorry
end Sublemma.OEIS
