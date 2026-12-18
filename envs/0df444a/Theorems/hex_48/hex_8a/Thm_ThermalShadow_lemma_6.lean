-- Prove2me | Theorems.hex_48.hex_8a.Thm_ThermalShadow_lemma_6
-- name    : ThermalShadow.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:39.080324+00:00
-- url     : https://prove2.me/theorems/488a7b0d-141c-5e0a-9dca-ff8a9dc726c4
-- title:
--   Lemma 6 (corrected: ℝ^ky → ℝ^k) — sample lower bounds transfer from i.i.d. sampling of $p\in P$ to sampling a random $K$-subset with bin proportions $r(p)$
-- statement:
--   Let $f:\Delta_m\to V$ map into a metric space $(V,D)$ (the paper: $\mathbb R^k$ with a metric $D$) with $D(f(p),f(q))\le L\,d_{TV}(p,q)$ for all $p,q\in\Delta_m$. Let $\varepsilon,\delta>0$, $P\subseteq\Delta_m$ and $S\in\mathbb N$. Assume every (randomized) algorithm using $S$ i.i.d. samples from an unknown $p\in P$ fails, for some $p\in P$, to output $v$ with $D(f(p),v)\le2\varepsilon$ with probability at least $1-3\delta$.
--
--   Let $K\ge\max\{Lm/(2\varepsilon),Sm/(2\delta),S^2/(2\delta)\}$ and $n\ge\log_2(mK)$, and partition $\{0,1\}^n$ into $m$ bins whose sizes differ by at most $1$. Then every algorithm using $S$ i.i.d. uniform samples from the elements of $I$ fails, for some $q=r(p)$ with $p\in P$, to output $v$ with $D(f(q),v)\le\varepsilon$ with probability at least $1-\delta$. Here $I$ is uniformly random among the $K$-subsets with $|I\cap B_i|=Kq_i$. That is, at least $S+1$ samples are needed.
--
--   Differences from the source:
--   - correction: outputs a value v ∈ ℝ^ky → outputs in the same space V as f; reason: typo: f maps into ℝ^k and the conclusion has v ∈ ℝ^k on the same page; nothing is excluded
--   - generalization: f : Δ_m → ℝ^k with a metric D on ℝ^k → f into any metric space V with its Borel σ-algebra; reason: (ℝ^k, D) is an instance
--   - reading: any algorithm … must use at least S + 1 samples → every randomized algorithm (a map from transcripts to probability measures on V) using exactly S samples fails for some distribution in the class; reason: an algorithm using fewer samples can be padded to S; the paper's algorithms may be randomized
--   - encoding: ε, δ unspecified → 0 < ε and 0 < δ; reason: accuracy and probability parameters; K's bound divides by them
--   - encoding: an unknown q ∈ r(P), I uniform with |I ∩ B_i|/|I| = q_i → q = r(p) for p ∈ P; I uniform among the K-subsets with the integer counts K q_i; reason: same objects
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Lemma 6, p. 19

import Mathlib
import Definitions.hex_a7.hex_6e.Def_ThermalShadow_SubsetSampling

/-!
# Lemma 6 — sample lower bounds transfer from i.i.d. sampling to sampling a random `K`-subset

Chen, Gilyén, arXiv:2603.16845v2, Lemma 6, p. 19 (proof pp. 19–21).

**Setting.**
* `Δ_m` is the probability simplex.
* The target `f : Δ_m → V` maps into a metric space `(V, D)`; the paper has `V = ℝ^k` with a
  metric `D`, and its "ℝ^ky" is a typo for `ℝ^k`. `f` is `L`-Lipschitz from total variation to
  `D`: `D(f(p), f(q)) ≤ L d_TV(p, q)`.
* Algorithms are randomized: given their samples, they output a probability measure on `V`.
* `ε, δ > 0`.

**Hypothesis (i.i.d. lower bound).** Every algorithm that uses `S` i.i.d. samples of an unknown
`p ∈ P ⊆ Δ_m` fails, for some `p ∈ P`, to output `v` with `D(f(p), v) ≤ 2ε` with probability at
least `1 − 3δ`. That is, success needs at least `S + 1` samples; an algorithm using fewer samples
can be padded to use exactly `S`.

**Parameters.** `K ≥ max{Lm/(2ε), Sm/(2δ), S²/(2δ)}` and `n ≥ log₂(mK)`. `{0,1}^n` is partitioned
into `m` bins whose sizes differ by at most `1`.

**Conclusion (subset sampling).** Every algorithm that sees `S` i.i.d. uniform samples from the
elements of `I` fails, for some unknown `q ∈ r(P)`, to output `v` with `D(f(q), v) ≤ ε` with
probability at least `1 − δ`. Here `q = r(p)` with `p ∈ P`, and `I` is uniformly random among the
`K`-subsets with `|I ∩ B_i| = K q_i`. The probability is over `I`, the samples and the algorithm's
coins.
-/

namespace ThermalShadow

open MeasureTheory

/-- **Lemma 6** (arXiv:2603.16845v2, p. 19). -/
theorem lemma_6 {m : ℕ} {V : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (f : (Fin m → ℝ) → V) (L ε δ : ℝ) (P : Set (Fin m → ℝ)) (S K n : ℕ)
    (bin : (Fin n → Bool) → Fin m)
    (hε : 0 < ε) (hδ : 0 < δ) (hP : P ⊆ stdSimplex ℝ (Fin m))
    (hLip : ∀ p ∈ stdSimplex ℝ (Fin m), ∀ q ∈ stdSimplex ℝ (Fin m),
      dist (f p) (f q) ≤ L * tvDist p q)
    (hLB : ∀ alg : (Fin S → Fin m) → Measure V, (∀ x, IsProbabilityMeasure (alg x)) →
      ∃ p ∈ P, algSuccess (iidProb p) alg (Metric.closedBall (f p) (2 * ε)) < 1 - 3 * δ)
    (hK1 : L * m / (2 * ε) ≤ K) (hK2 : (S : ℝ) * m / (2 * δ) ≤ K)
    (hK3 : (S : ℝ) ^ 2 / (2 * δ) ≤ K)
    (hn : Real.logb 2 ((m : ℝ) * K) ≤ n) (hbin : IsBalancedBins bin) :
    ∀ alg : (Fin S → (Fin n → Bool)) → Measure V, (∀ y, IsProbabilityMeasure (alg y)) →
      ∃ p ∈ P, algSuccess (subsetProb K bin fun i => (roundCount K p i).toNat) alg
        (Metric.closedBall (f (roundDist K p)) ε) < 1 - δ := by sorry

end ThermalShadow
