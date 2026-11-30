-- Prove2me | Theorems.hex_13.hex_67.Thm_IdentityTesting39_ExactRadius_head_poisson_hellinger
-- name    : IdentityTesting39.ExactRadius.head_poisson_hellinger
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:41:40.283962+00:00
-- url     : https://prove2.me/theorems/136787ad-e08e-487d-8f37-11bf088959ea
-- title:
--   Total variation between product Poisson laws is at most the Poisson Hellinger distance
-- statement:
--   Let $\iota$ be a finite label set, $n\ge 0$, and let $a,b\in\mathbb R^{\iota}$ (negative coordinates are read as zero intensity). Write $\mathrm{Poi}(n a)=\bigotimes_{i\in\iota}\mathrm{Poi}(n a_i^+)$ for the law of independent Poisson counts. Then
--
--   $$\operatorname{TV}\bigl(\mathrm{Poi}(na),\mathrm{Poi}(nb)\bigr)\le \sqrt{\,n\sum_{i\in\iota}\bigl(\sqrt{a_i^+}-\sqrt{b_i^+}\bigr)^2\,},$$
--
--   where $\operatorname{TV}(P,Q)=\sup_A|P(A)-Q(A)|$.
--
--   This is the Poisson Hellinger bound used in §6.3 and §9.2 to compare product Poisson laws with nearby intensities; combined with the mean-cost comparison (11) it controls the distance from the null law $\mathrm{Poi}(nq)$.
--
--   **Formalization Note** Square roots are `Real.sqrt`, which vanishes on negative arguments, matching the truncation `Real.toNNReal` in `poissonExperiment`.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §6.3 (printed p.9: 'By (11), the normalized deterministic mean law differs from q by O(j^{1/4})' and 'Changing the independent head mean ... costs at most sqrt(nV')/(1-β')') and §9.2 (printed p.13: 'Use the Poisson Hellinger bound')

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace IdentityTesting39.ExactRadius

/-- §6.3 / §9.2, printed pp.9 and 13: Poisson Hellinger bound for product Poisson laws. -/
theorem head_poisson_hellinger {ι : Type} [Fintype ι] (n : ℝ) (hn : 0 ≤ n) (a b : ι → ℝ) :
    MarkovChainCLT.tvDist (poissonExperiment n a) (poissonExperiment n b) ≤
      Real.sqrt (n * ∑ i, (Real.sqrt (a i) - Real.sqrt (b i))^2) := by sorry

end IdentityTesting39.ExactRadius
