-- Prove2me | Theorems.hex_3d.hex_5d.Thm_GirthFiltering_RandomFiltering_estimator_guarantee
-- name    : GirthFiltering.RandomFiltering.estimator_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:02:46.526269+00:00
-- url     : https://prove2.me/theorems/3d5d5830-964a-53a0-be42-4a9172f3d069
-- title:
--   Algorithm 1: approximation guarantee and charged running time
-- statement:
--   There is an absolute constant $C>0$ such that for every admissible input $G$ with $n$ vertices and $m$ edges, every $s>0$ and $0<\delta<1$, with $N=\lceil 12e^s\ln(2/\delta)\rceil$ and $r=\lceil Ne^{-s}/2\rceil$:
--
--   1. $1\le r\le N$;
--   2. on every tape the charged cost is at most $C(m+1)N$ and at most $C(m+1)e^s\ln(2/\delta)$, and at most $C$ when $m=0$;
--   3. the answer is $+\infty$ on forests and $0$ when a zero-weight cycle exists;
--   4. when $0<g<\infty$,
--   $$\Pr\Bigl[g\le\widehat g\le\Bigl(1+\frac{\ln(8mn(2m+1))}{s}\Bigr)g\Bigr]\ge1-\delta;$$
--   5. on the positive core with $n'$ vertices and $m'$ edges, the selected threshold $\widehat T$ is almost surely in $(0,\infty)$, the answer is $\widehat g=(s+\ln(8m'n'(2m'+1)))/\widehat T$ whenever $0<\widehat T<\infty$, and the confidence event
--   $$\frac{s}{g}\le\widehat T\le\frac{s+\ln(8m'n'(2m'+1))}{g},\qquad g\le\widehat g\le\Bigl(1+\frac{\ln(8m'n'(2m'+1))}{s}\Bigr)g$$
--   is measurable with probability at least $1-2\exp(-Ne^{-s}/12)\ge1-\delta$.
--
--   This is the correctness and running-time analysis of Algorithm 1 in Section 3.2.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Algorithm 1 (p. 3) and Section 3.2 (pp. 6-7)

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem estimator_guarantee :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : WeightedGraph), Admissible G →
      ∀ (s δ : ℝ), 0 < s → 0 < δ → δ < 1 →
        1 ≤ sampleCount s δ ∧ 1 ≤ sampleRank s δ ∧
        sampleRank s δ ≤ sampleCount s δ ∧
        (∀ ω : Tape G (sampleCount s δ),
          (executionCost G s δ ω : ℝ) ≤ C * (G.q + 1 : ℕ) * (sampleCount s δ : ℝ) ∧
          (executionCost G s δ ω : ℝ) ≤
            C * (G.q + 1 : ℕ) * Real.exp s * Real.log (2 / δ)) ∧
        (G.q = 0 → ∀ ω : Tape G (sampleCount s δ),
          (executionCost G s δ ω : ℝ) ≤ C) ∧
        (girth G = ⊤ → ∀ ω, estimate G s δ ω = ⊤) ∧
        (girth G = 0 → ∀ ω, estimate G s δ ω = 0) ∧
        (0 < girth G ∧ girth G < ⊤ →
          ENNReal.ofReal (1 - δ) ≤ trialLaw G (sampleCount s δ)
            {ω | Accurate G (1 + Real.log (sizeFactor G.n G.q) / s)
              (estimate G s δ ω)}) ∧
        (∀ (nv : ℕ) (es : List ActiveEdge),
          (runCharged (prepare G)).1 = .positive nv es →
          (∀ᵐ ω ∂trialLaw G (sampleCount s δ),
            (0 : EReal) < selectedThreshold G s δ ω ∧
            selectedThreshold G s δ ω < ⊤) ∧
          (∀ ω, (0 : EReal) < selectedThreshold G s δ ω →
            selectedThreshold G s δ ω < ⊤ →
            estimate G s δ ω = ENNReal.ofReal
              ((s + Real.log (sizeFactor nv es.length)) /
                (selectedThreshold G s δ ω).toReal)) ∧
          MeasurableSet (confidenceEvent G s δ nv es.length) ∧
          ENNReal.ofReal (1 - 2 * Real.exp
            (-(sampleCount s δ : ℝ) * Real.exp (-s) / 12)) ≤
              trialLaw G (sampleCount s δ) (confidenceEvent G s δ nv es.length) ∧
          ENNReal.ofReal (1 - δ) ≤
            trialLaw G (sampleCount s δ) (confidenceEvent G s δ nv es.length)) := by sorry

end GirthFiltering.RandomFiltering
