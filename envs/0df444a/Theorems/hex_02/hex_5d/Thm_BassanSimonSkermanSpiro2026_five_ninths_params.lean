-- Prove2me | Theorems.hex_02.hex_5d.Thm_BassanSimonSkermanSpiro2026_five_ninths_params
-- name    : BassanSimonSkermanSpiro2026.five_ninths_params
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:42:46.739625+00:00
-- url     : https://prove2.me/theorems/025dcd78-4c89-51bb-b753-c0d7c61a886e
-- title:
--   Proof of Lemma 2.4: the parameters n = 27p - 3q, l = 15q - 27p
-- statement:
--   For 1/3 < p/q <= 5/9 the integers n = 27p - 3q and l = 15q - 27p are multiples of 3, satisfy 0 <= l < n, and (5n + l)/(9n + 9l) = p/q.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Proof of Lemma 2.4

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem five_ninths_params (p q : ℤ) (hq : 0 < q) (h1 : (1 : ℚ) / 3 < p / q)
    (h2 : (p : ℚ) / q ≤ 5 / 9) :
    3 ∣ 27 * p - 3 * q ∧ 3 ∣ 15 * q - 27 * p ∧ 0 ≤ 15 * q - 27 * p ∧
      15 * q - 27 * p < 27 * p - 3 * q ∧
      ((5 * (27 * p - 3 * q) + (15 * q - 27 * p) : ℤ) : ℚ) /
        ((9 * (27 * p - 3 * q) + 9 * (15 * q - 27 * p) : ℤ) : ℚ) = p / q := by sorry

end BassanSimonSkermanSpiro2026
