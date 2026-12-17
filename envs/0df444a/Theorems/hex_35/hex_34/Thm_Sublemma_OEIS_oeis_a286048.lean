-- Prove2me | Theorems.hex_35.hex_34.Thm_Sublemma_OEIS_oeis_a286048
-- name    : Sublemma.OEIS.oeis_a286048
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:12.0943+00:00
-- url     : https://prove2.me/theorems/35341b60-2ded-50e0-a6af-22b951ca8104
-- title:
--   A286048: 2n - a(n) is 0 or 1 for the positions of 1 in the {011->1}-transform of Thue-Morse
-- statement:
--   # A286048: 2n - a(n) is 0 or 1 for the positions of 1 in the {011->1}-transform of Thue-Morse
--
--   Source: https://oeis.org/A286048
--   Credit: @ivillar
--
--   Status: known result (Michel Dekking, Apr 12 2022; conjecture of Clark Kimberling, May 07 2017)
--
--   A286048 (Clark Kimberling, May 07 2017), offset 1: positions of 1 in A286046; complement of A286047; data
--   1, 3, 5, 8, 9, 11, 14, 15, 17, 19, 21, 24, ...
--   A286046: {011->1}-transform of the Thue-Morse word A010060; its program applies
--   StringReplace[w, {011 -> 1}] to a prefix w of the Thue-Morse word; data 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, ...
--   A010060 (offset 0): the Thue-Morse sequence 0, 1, 1, 0, 1, 0, 0, 1, ..., the parity of the number of
--   1's in the binary expansion of n.
--
--   Conjecture (Kimberling, in the entry): 2n - a(n) is in {0,1} for n >= 1. Michel Dekking notes
--   (Apr 12 2022) that this is equivalent to A286046 being a concatenation of the 2-blocks 01 and 10,
--   which can be read off from the structure of A286046, so the conjecture holds.
--
--   Formalization notes:
--   * `tm n` is the parity of the number of 1s in the binary expansion of n (A010060, offset 0).
--   * The transform is StringReplace with the single rule 011 -> 1 applied to the infinite word t,
--     read from the left: at each position, a 011 starting there is replaced by 1 and skipped, and any
--     other letter is copied. `pos k` is the position of t read for the output letter k (from 0), and
--     `w k` is that output letter: 1 if 011 starts at `pos k`, and t(pos k) otherwise. So `w` is
--     A286046 indexed from 0 (the same reading as the statement of A286050 on main, for the rule
--     110 -> 1).
--   * `a n` adds 1 to the 0-based index of the n-th 1 of `w`, so positions count from 1 as in the
--     entries; `Nat.nth` counts its argument from 0.
--   * `main` states the conjecture with integer subtraction: 2n - a(n) = 0 or 1 for all n >= 1.
-- source:
--   https://oeis.org/A286048

import Mathlib
import Definitions.hex_19.hex_72.Def_Sublemma_Rem_oeis_a286048

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a286048 : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℤ) - a n = 0 ∨ 2 * (n : ℤ) - a n = 1) := by sorry
end Sublemma.OEIS
