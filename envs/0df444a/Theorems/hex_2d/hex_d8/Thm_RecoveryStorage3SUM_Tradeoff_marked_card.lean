-- Prove2me | Theorems.hex_2d.hex_d8.Thm_RecoveryStorage3SUM_Tradeoff_marked_card
-- name    : RecoveryStorage3SUM.Tradeoff.marked_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:34:54.181697+00:00
-- url     : https://prove2.me/theorems/2dd8c223-c9f0-559d-9dad-1b97123ac99e
-- title:
--   Size of the marked set: $|R+B|\le 3n^{2-\delta}$
-- statement:
--   Sections 3.1 and 5.1, the marked set.
--
--   Let $R,B$ be finite sets of integers, and let $C^\star=R+B=\{a+b: a\in R,\ b\in B\}$ be the set of marked values. Let $n>0$ and $\delta$ be real, with $|R|\le3n^{1-\delta}$ (the sample size of Section 3.1) and $|B|\le n$. Then
--   $$|C^\star|\le|R|\,|B|\qquad\text{and}\qquad |C^\star|\le 3\,n^{2-\delta}.$$
--
--   Computing $C^\star$ therefore takes $\widetilde O(|R|\cdot n)=\widetilde O(n^{2-\delta})$ time, which is the first term of the query time in Section 5.1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1 (marked set), p.6, and §5.1 (query time), p.14

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction

set_option autoImplicit false

namespace RecoveryStorage3SUM.Tradeoff

open RecoveryStorage3SUM.Adaptive

/-- Sections 3.1 and 5.1: the marked set `C⋆ = R + B` has at most `|R| |B|` elements; with
`|R| ≤ 3 n^{1-δ}` and `|B| ≤ n` this is at most `3 n^{2-δ}`, the size (and, up to logarithmic
factors, the computation time) of `C⋆`. -/
theorem marked_card (R B : Finset ℤ) (n δ : ℝ) (hn : 0 < n) (hR : (R.card : ℝ) ≤ 3 * n ^ (1 - δ))
    (hB : (B.card : ℝ) ≤ n) :
    (markedSet R B).card ≤ R.card * B.card ∧
      ((markedSet R B).card : ℝ) ≤ 3 * n ^ (2 - δ) := by sorry

end RecoveryStorage3SUM.Tradeoff
