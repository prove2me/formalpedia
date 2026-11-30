-- Prove2me | Theorems.hex_1e.hex_ba.Thm_RecoveryStorage3SUM_Tradeoff_half_tail
-- name    : RecoveryStorage3SUM.Tradeoff.half_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:06:02.722255+00:00
-- url     : https://prove2.me/theorems/1eba27aa-e114-4da6-aa07-a974c077ad4a
-- title:
--   Lemma 4.4: $\binom{J}{k}q^k\le(2\sqrt q)^J$ for $k\ge J/2$
-- statement:
--   Binomial tail estimate completing the proof of Lemma 4.4 (many clean runs), p.11.
--
--   Let $J,k$ be natural numbers with $2k\ge J$, and let $0\le q\le1$. Then
--
--   $$\binom{J}{k}q^{k}\le\bigl(2\sqrt q\bigr)^{J}=(4q)^{J/2}.$$
--
--   Each of the $J$ independent runs is unclean for a fixed target with probability $q=O(1/\log^2 n)$. Combined with the bound $\Pr[\text{at least }k\text{ unclean runs}]\le\binom Jk q^k$ for $k=\lceil J/2\rceil$, this shows that fewer than $J/2$ runs are clean with probability at most $(4q)^{J/2}$. For $J=\Theta(\log n)$ this is $n^{-\omega(1)}$, which survives the union bound over the $n^{O(1)}$ targets.
--
--   **Formalization Note** $\sqrt q$ is `Real.sqrt q`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 (Chernoff step), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.4, p.11: for `k ≥ J/2` and `0 ≤ q ≤ 1`, the tail bound `C(J, k) q^k` for
having at least `k` unclean runs is at most `(2 √q)^J = (4q)^{J/2}`, which is `n^{-ω(1)}`-small
for `q = O(1/log² n)` and `J = Θ(log n)`. -/
theorem half_tail (J k : ℕ) (hk : J ≤ 2 * k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (J.choose k : ℝ) * q ^ k ≤ (2 * Real.sqrt q) ^ J := by sorry

end RecoveryStorage3SUM.Tradeoff
