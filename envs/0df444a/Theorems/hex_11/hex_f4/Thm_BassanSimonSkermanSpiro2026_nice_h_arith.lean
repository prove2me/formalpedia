-- Prove2me | Theorems.hex_11.hex_f4.Thm_BassanSimonSkermanSpiro2026_nice_h_arith
-- name    : BassanSimonSkermanSpiro2026.nice_h_arith
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:43:29.889093+00:00
-- url     : https://prove2.me/theorems/11f4a596-e84d-5cdf-96b3-54e34618d8f8
-- title:
--   Proof of Lemma 3.7: the arithmetic
-- statement:
--   If 0 < alpha <= 1/6, alpha/2 <= beta <= alpha and 1/3 + beta <= p <= 2/3 - beta, then p(1 - p) >= 2/9 + alpha/8 and 1 - 2(2/9 + 19 alpha/200) <= 5/9 - alpha/10.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Proof of Lemma 3.7

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem nice_h_arith (α β p : ℝ) (hα : 0 < α) (hα6 : α ≤ 1 / 6) (hβ1 : α / 2 ≤ β) (hβ2 : β ≤ α)
    (hp1 : 1 / 3 + β ≤ p) (hp2 : p ≤ 2 / 3 - β) :
    2 / 9 + α / 8 ≤ p * (1 - p) ∧ 1 - 2 * (2 / 9 + 19 * α / 200) ≤ 5 / 9 - α / 10 := by sorry

end BassanSimonSkermanSpiro2026
