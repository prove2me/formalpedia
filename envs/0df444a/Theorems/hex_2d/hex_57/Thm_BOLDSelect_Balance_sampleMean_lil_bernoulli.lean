-- Prove2me | Theorems.hex_2d.hex_57.Thm_BOLDSelect_Balance_sampleMean_lil_bernoulli
-- name    : BOLDSelect.Balance.sampleMean_lil_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T17:59:16.524801+00:00
-- url     : https://prove2.me/theorems/2d571441-5a02-576f-9610-dcc41eacb309
-- title:
--   Bernoulli sample means: law-of-the-iterated-logarithm rate
-- statement:
--   A law-of-the-iterated-logarithm rate for Bernoulli sample means: almost surely, the sample mean of $k$ i.i.d. Bernoulli observations is eventually within $(1+\varepsilon)\sqrt{\log\log k/(2k)}$ of the success probability.
--
--   Let $Y_0,Y_1,\dots$ be independent random variables on a probability space, each with the Bernoulli law $(1-p)\delta_0+p\delta_1$, where $p\in[0,1]$. Fix $\varepsilon>0$. Then, almost surely, for all sufficiently large $k$,
--   $$
--   \Big|\frac1k\sum_{j<k}Y_j-p\Big|\le(1+\varepsilon)\sqrt{\frac{\log\log k}{2k}} .
--   $$
--
--   This is the Bernoulli counterpart of `sampleMean_lil_gaussian`. Bounds of this form drive the proof outlines of Theorems 3 and 4 (pp. 3374–3375). They give the $O(\sqrt{n\log\log n})$ bounds on the gaps between samples, and the $O(\sqrt{\log\log n/n})$ bound on the change of $u^n_{x^*,x}$ between time $n$ and time $n+m$. Bernoulli outputs are the discrete example the paper singles out (pp. 3372–3373). The constant $\sqrt{1/2}$ reflects the variance proxy $1/4$ of a $[0,1]$-valued variable (Hoeffding's lemma).
--
--   **Formalization Note** The law of each $Y_j$ is stated as `P.map (Y j)`, and independence as `iIndepFun Y P`. "For all sufficiently large $k$" is `∀ᶠ k in atTop`, inside the almost-sure quantifier.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, pp. 3374-3375, proof outlines of Theorems 3 and 4: O(sqrt(n log log n)) gap bounds and |u^n - u^(n+m)| = O(sqrt(log log n / n)); Bernoulli case (pp. 3372-3373); LIL via Azuma 1967, Theorem 2

import Mathlib
import Definitions.hex_89.hex_be.Def_AzumaWeightedSums_IteratedLog_ClassG
import Definitions.hex_a9.hex_29.Def_AzumaWeightedSums_IteratedLog_WeightedSums

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace BOLDSelect.Balance

theorem sampleMean_lil_bernoulli {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (Y : ℕ → Ω → ℝ)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P)
    (hlaw : ∀ k, P.map (Y k) =
      ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |(∑ j ∈ Finset.range k, Y j ω) / k - p|
        ≤ (1 + ε) * Real.sqrt (Real.log (Real.log k) / (2 * k)) := by sorry

end BOLDSelect.Balance
