-- Prove2me | Theorems.hex_0d.hex_dc.Thm_Sublemma_OEIS_oeis_a145553
-- name    : Sublemma.OEIS.oeis_a145553
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:50.26502+00:00
-- url     : https://prove2.me/theorems/0ddc57bf-71bb-58d7-b002-9e605f4885b2
-- title:
--   A145553: Numbers n such that n^2 can be expressed as the sum of 2 positive cubes in exactly 2 different ways.
-- statement:
--   # A145553: Numbers n such that n^2 can be expressed as the sum of 2 positive cubes in exactly 2 different ways.
--
--   Source: https://oeis.org/A145553
--   Credit: @darealpandaboi
--
--   Conjecture: this is an infinite sequence.
--
--   Translation notes.
--   * Different ways are unordered: pairs 1 <= x <= y with x^3 + y^3 = m (x^3 + y^3 = y^3 + x^3 is
--     one way).
--   * This reproduces the listed data: n^2 has exactly 2 ways for the first 15 terms, and an exhaustive search with n^2 below 5*10^10 finds exactly 77976 and 223587 (checked by computer).
-- source:
--   https://oeis.org/A145553

import Mathlib
import Definitions.hex_99.hex_42.Def_Sublemma_Rem_oeis_a145553

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a145553 : {n : ℕ | r (n ^ 2) = 2}.Infinite := by sorry
end Sublemma.OEIS
