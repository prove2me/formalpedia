-- Prove2me | Theorems.hex_01.hex_48.Thm_LowRandomnessDP_KNorm_Aux_pi_count_tail
-- name    : LowRandomnessDP.KNorm.Aux.pi_count_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:52.274659+00:00
-- url     : https://prove2.me/theorems/014872ff-f9e8-596f-b7d2-796cb50c75ad
-- title:
--   Tail bound for the number of i.i.d. samples falling in a set
-- statement:
--   Let $\mu$ be a probability measure, $A$ a measurable set with $\mu(A)\le p$, and let $\omega_1,\dots,\omega_s$ be independent samples from $\mu$. For every integer $t\ge1$,
--   $$
--   \Pr\big[\#\{i:\omega_i\in A\}\ge t\big]\ \le\ \Big(\frac{e\,s\,p}{t}\Big)^t .
--   $$
--
--   This is the concentration step in the proof of Lemma 3.1: the number of random points of $S$ in a ball is a sum of $s$ independent Bernoulli variables, and it exceeds a constant multiple of its mean only with exponentially small probability. (The bound follows from a union bound over $t$-subsets of indices together with $t!\ge(t/e)^t$.)
-- source:
--   Ghentiyala–Kamath–Kumar–Manurangsi, Overcoming the Randomness-Utility Trade-off in Answering Differentially Private Linear Queries, STOC 2027 submission #514, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/514.pdf, §3.1 proof of Lemma 3.1 (PDF p. 10): the Chernoff/union step bounding the number of random points in a ball

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LowRandomnessDP.KNorm.Aux

theorem pi_count_tail {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A)
    (s t : ℕ) (ht : 0 < t) (p : ℝ) (hp : 0 ≤ p) (hμA : μ A ≤ ENNReal.ofReal p) :
    Measure.pi (fun _ : Fin s => μ) {ω | t ≤ {i : Fin s | ω i ∈ A}.ncard} ≤
      ENNReal.ofReal ((Real.exp 1 * s * p / t) ^ t) := by sorry

end LowRandomnessDP.KNorm.Aux
