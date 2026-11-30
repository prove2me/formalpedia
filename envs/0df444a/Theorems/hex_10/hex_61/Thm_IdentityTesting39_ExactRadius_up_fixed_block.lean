-- Prove2me | Theorems.hex_10.hex_61.Thm_IdentityTesting39_ExactRadius_up_fixed_block
-- name    : IdentityTesting39.ExactRadius.up_fixed_block
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:17.78842+00:00
-- url     : https://prove2.me/theorems/10610df9-8bbb-5cae-9d4e-a2f1257d5fc9
-- title:
--   From a Poisson rejection region to a fixed-sample admissible test
-- statement:
--   Let $q$ be a probability vector on a finite label set $\iota$, let $\varepsilon\in\mathbb R$ and $n>0$, and let $R\subseteq\mathbb N^\iota$ be a rejection region for count vectors. For a probability vector $p$ write $\mathbb P_p$ for the law of independent counts $X_i\sim\mathrm{Poi}(np_i)$. Suppose
--
--   $$\mathbb P_q(R)\le\frac15\qquad\text{and}\qquad \mathbb P_p(R^{\mathrm c})\le\frac1{10}\quad\text{for every probability vector }p\text{ with }\operatorname{TV}(p,q)>\varepsilon.$$
--
--   Then there is an admissible fixed sample size $m$ for testing $q$ against the strict alternative $\operatorname{TV}(p,q)>\varepsilon$ (a randomized test on $m$ i.i.d. observations with both errors at most $1/3$) with
--
--   $$m\le 9(n+1).$$
--
--   This is the fixed-block conversion at the end of §4: a Poissonized test is simulated from a fixed block of observations, so upper bounds proved for Poisson sampling transfer to the fixed-sample complexity $N^*(q,\varepsilon)$ with a constant-factor loss.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §4 last paragraph (printed p.6, PDF p.7): 'simulate Poisson sampling using a fixed block of O(n+1) observations, returning an arbitrary answer on the exponentially unlikely count overflow'

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §4, last paragraph, printed p.6 / PDF p.7: the fixed-block conversion. A rejection region for
independent Poisson(n·p_i) counts with null error at most 1/5 and error at most 1/10 on every
strict alternative yields an admissible fixed-sample test with at most 9(n+1) observations. -/
theorem up_fixed_block {ι : Type} [Fintype ι] (q : ι → ℝ) (ε n : ℝ) (R : Set (ι → ℕ))
    (hq : ProbabilityVector q) (hn : 0 < n)
    (hnull : (poissonExperiment n q R).toReal ≤ 1/5)
    (halt : ∀ p, ProbabilityVector p → ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q →
      (poissonExperiment n p Rᶜ).toReal ≤ 1/10) :
    ∃ m ∈ admissibleSizes q ε, (m : ℝ) ≤ 9*(n+1) := by sorry

end IdentityTesting39.ExactRadius
