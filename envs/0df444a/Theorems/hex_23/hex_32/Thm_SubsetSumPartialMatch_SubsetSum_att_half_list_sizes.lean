-- Prove2me | Theorems.hex_23.hex_32.Thm_SubsetSumPartialMatch_SubsetSum_att_half_list_sizes
-- name    : SubsetSumPartialMatch.SubsetSum.att_half_list_sizes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:02:39.947477+00:00
-- url     : https://prove2.me/theorems/233284ef-bc3f-50a2-95a2-3cd165e26416
-- title:
--   Half-list sizes in Lemma 2.7: $2^{5n/12+O(1)}$ and $2^{(1/2-\xi/6)n+O(1)}$
-- statement:
--   Let $l,r\ge0$ and $\xi>0$ be reals with $l+r\le\tfrac12-2\xi$, let $6\mid n$, $n>0$, and let $w\le n/6$ be a layer with split point $\ell=\ell(n,w)$ (the largest even integer at most $\tfrac n6(1+h(s)+s-2(l-r)(1-s))$, $s=3w/n$).
--
--   The four half-lists of the proof of Lemma 2.7 satisfy
--
--   $$|A_1|,\ |A_2|\ \le\ 2^{5n/12+1},\qquad |B_1|,\ |B_2|\ \le\ 2^{(1/2-\xi/6)n+2}.$$
--
--   Here $A_1$ ($A_2$) consists of the binary vectors supported on the first (second) half of the first $n/3+\ell$ coordinates; $B_1$ consists of the vectors with entries in $\{-1,0,1\}$ on the first half of the prefix (coordinates $<n/6$), binary on the first half of the outside block, zero elsewhere, and with at most $w$ nonzero prefix entries; $B_2$ is the same with the second halves.
--
--   These bounds show that the meet-in-the-middle generation of surviving records costs $2^{o(n)}(2^{5n/12}+2^{(1/2-\xi/6)n}+N_L+N_R)$.
--
--   **Formalization Note** The half-lists are `leftHalf1/2`, `rightHalf1/2` of the definition file `AttIface`, with the halves split at `leftMid` and `rightMid`.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Lemma 2.7, pp. 13–14 (left half-lists have at most 2^{5n/12+O(1)} entries; right half-list size exponent n/6+sn/3+(2n/3−ℓ)/2 ≤ (1/2−ξ/6)n+O(1) using l−r ≤ 1/2−2ξ, h(s) ≥ 2s and s ≤ 1/2).

import Mathlib
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface
namespace SubsetSumPartialMatch.SubsetSum

/-- The half-list sizes in the proof of Lemma 2.7 (pp. 13–14). With `ℓ = splitPoint n l r s`,
`s = 3w/n ≤ 1/2`, `l, r ≥ 0` and `l + r ≤ 1/2 - 2ξ`, the left half-lists have at most
`2^{5n/12 + 1}` entries (as `ℓ ≤ n/2`), and the right half-lists (half-prefixes with at most
`sn/3` nonzero entries) at most `2^{(1/2 - ξ/6) n + 2}` entries, by
`Σ_{j ≤ sn/3} C(n/6, j) 2^j ≤ 2^{n/6 + sn/3}`, `h(s) ≥ 2s` and `l - r ≤ 1/2 - 2ξ`. -/
theorem att_half_list_sizes {l r ξ : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) {n : ℕ} (hn : 6 ∣ n) (hpos : 0 < n) (w : ℕ) (hw : w ≤ n / 6) :
    ((leftHalf1 n (splitPoint n l r (density n w))).card : ℝ) ≤
        (2 : ℝ) ^ (5 * (n : ℝ) / 12 + 1) ∧
      ((leftHalf2 n (splitPoint n l r (density n w))).card : ℝ) ≤
        (2 : ℝ) ^ (5 * (n : ℝ) / 12 + 1) ∧
      ((rightHalf1 n (splitPoint n l r (density n w)) w).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 2 - ξ / 6) * n + 2) ∧
      ((rightHalf2 n (splitPoint n l r (density n w)) w).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 2 - ξ / 6) * n + 2) := by sorry

end SubsetSumPartialMatch.SubsetSum
