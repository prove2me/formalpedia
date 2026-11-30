-- Prove2me | Theorems.hex_21.hex_6d.Thm_FrozenGapPeriodThreeCollatz_xxy_no_fixed_point
-- name    : FrozenGapPeriodThreeCollatz.xxy_no_fixed_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:49:39.967138+00:00
-- url     : https://prove2.me/theorems/216de437-4b4d-5957-8f84-77fcb48089b4
-- title:
--   Strict frozen-gap macro words XXY with distinct equal-count blocks never close
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. If $X\ne Y$ are words over $\{1,2\}$ with the same letter counts, then the composite along $XXY$ has no integer fixed point, at every block length. Proof: both blocks have slope $A=3^{7U+10V}$ and denominator $D=2^{11U+16V}$; the intercepts satisfy $0\le B<D^2$ (from a one-pass bound $901693B+1226043D\le1935360\cdot2187^U65536^V\le901693D^2$), so $|B_Y-B_X|<D^2\le D^2+DA+A^2$; distinct equal-count words have distinct intercepts; and closure of $XXY$ forces $D^2+DA+A^2\mid B_Y-B_X$ by the pure period-three obstruction.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapPeriodThreeCollatz
open BalancedFrozenGap
theorem xxy_no_fixed_point (X Y : List Bool) (hF : X.count false = Y.count false)
    (hT : X.count true = Y.count true) (hne : X ≠ Y) :
    ¬ ∃ z : ℤ, wordMap (X ++ X ++ Y) (z : ℚ) = z := by sorry
end FrozenGapPeriodThreeCollatz
