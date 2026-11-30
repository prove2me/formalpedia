-- Prove2me | Theorems.hex_47.hex_c6.Thm_RecoveryStorage3SUM_Tradeoff_many_unclean
-- name    : RecoveryStorage3SUM.Tradeoff.many_unclean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:46:51.328028+00:00
-- url     : https://prove2.me/theorems/47c60770-e083-5087-bbdd-e5ca08a7eda5
-- title:
--   Lemma 4.4: at least $k$ of $J$ independent runs unclean w.p. $\le\binom{J}{k}q^k$
-- statement:
--   Tail bound for the number of unclean runs, used to complete the proof of Lemma 4.4 (many clean runs), p.11.
--
--   Let $F_1,\dots,F_J$ be mutually independent measurable events, where $F_j$ is the event that run $j$ is not clean for a fixed target. Suppose $\Pr[F_j]\le q$ for every $j$. Then for every $k\ge0$,
--
--   $$\Pr\bigl[\ |\{j:F_j\text{ occurs}\}|\ge k\ \bigr]\le\binom{J}{k}q^{k}.$$
--
--   Since each run is unclean with probability $q=O(1/\log^2 n)$, taking $k=\lceil J/2\rceil$ gives $\Pr[\text{fewer than }J/2\text{ clean runs}]\le2^J q^{J/2}=(4q)^{J/2}$. This tail bound plays the role of the Chernoff bound in the paper; with $J=\Theta(\log n)$ and a union bound over the $n^{O(1)}$ targets, it yields Lemma 4.4.
--
--   **Formalization Note** Mutual independence is Mathlib's `iIndepSet`; the count of occurring events uses classical decidability.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 (Chernoff step over the J runs), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory ProbabilityTheory

open Classical in
/-- Proof of Lemma 4.4, p.11 (tail bound for the number of unclean runs): if the `J` runs are
unclean independently, each with probability at most `q`, then at least `k` runs are unclean with
probability at most `C(J, k) q^k`. With `k = ⌈J/2⌉` and `q = O(1/log² n)` this shows that at least
`J/2` runs are clean with high probability. -/
theorem many_unclean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J k : ℕ) (F : Fin J → Set Ω) (hmeas : ∀ j, MeasurableSet (F j)) (hind : iIndepSet F μ)
    (q : ℝ) (hF : ∀ j, μ.real (F j) ≤ q) :
    μ.real {ω | k ≤ (Finset.univ.filter (fun j => ω ∈ F j)).card} ≤ (J.choose k : ℝ) * q ^ k := by sorry

end RecoveryStorage3SUM.Tradeoff
