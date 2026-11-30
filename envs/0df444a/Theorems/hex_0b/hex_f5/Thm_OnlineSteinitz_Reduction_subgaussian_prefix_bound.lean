-- Prove2me | Theorems.hex_0b.hex_f5.Thm_OnlineSteinitz_Reduction_subgaussian_prefix_bound
-- name    : OnlineSteinitz.Reduction.subgaussian_prefix_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:59.725144+00:00
-- url     : https://prove2.me/theorems/0bf58c09-f437-4258-bb5b-dfa25dbc0b24
-- title:
--   Theorem 2.1 (ii): subgaussian terminal sums give a high-probability ordering bound
-- statement:
--   There is an absolute constant $C>0$ with the following property. Let $T,d\ge1$, let the node tapes be independent with arbitrary laws, and let every internal node run a measurable signer of terminal subgaussian scale $\Sigma\ge1$ in dimension $d+1$ (in the sense of (2.2)) on the augmented vectors $(x_i,1)/\sqrt2$. Then for every fixed input $v_0,\dots,v_{T-1}$ in the Euclidean unit ball of $\mathbb R^d$ and every $0<\delta<1$, with probability at least $1-\delta$,
--   $$\operatorname{res}_{\max}(w)\le C\Sigma\Big[\log T+\sqrt{\log T\,\big(d+\log(1/\delta)\big)}\Big],$$
--   where $\operatorname{res}_{\max}(w)=\max_{0\le k\le T}\|\operatorname{res}_k(w)\|_2$ for the output $w$ of Algorithm 1. This is estimate (2.4) of Theorem 2.1 (ii).
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, Theorem 2.1 (ii), estimate (2.4) (p.7) and its proof (p.12)

import Definitions.hex_91.hex_14.Def_OnlineSteinitz_Reduction_Randomness

open MeasureTheory
open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem subgaussian_prefix_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (T d : ℕ), 0 < T → 0 < d →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Node T → Measure Ω)
        [∀ u, IsProbabilityMeasure (μ u)]
        (r : Node T → Signer (Vec (d + 1)) Ω),
      (∀ u ∈ internalNodes T, MeasurableSigner (r u)) → ∀ sigma : ℝ, 1 ≤ sigma →
      (∀ u ∈ internalNodes T, HasScale (μ u) u.2.val (r u) sigma) →
      ∀ v : Fin T → Vec d, (∀ i, ‖v i‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ENNReal.ofReal (1 - δ) ≤
          (tapeLaw μ) {ω | maxResidual (euclideanRun r v ω) ≤
            C * sigma * (Real.log T + Real.sqrt (Real.log T * (d + Real.log (1 / δ))))} := by sorry

end OnlineSteinitz.Reduction
