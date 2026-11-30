-- Prove2me | Theorems.hex_36.hex_44.Thm_IdentityTesting39_ExactRadius_sec9_poisson_hellinger
-- name    : IdentityTesting39.ExactRadius.sec9_poisson_hellinger
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:24.232042+00:00
-- url     : https://prove2.me/theorems/36447e84-8e24-42ee-9c85-57710dad03a1
-- title:
--   Hellinger bound for product Poisson laws
-- statement:
--   Let $\iota$ be a finite set, $n\ge0$, and let $p,p'\in[0,\infty)^\iota$ be nonnegative intensity vectors. For the product Poisson laws $P=\bigotimes_i\mathrm{Poi}(np_i)$ and $P'=\bigotimes_i\mathrm{Poi}(np'_i)$ on $\mathbb N^\iota$,
--
--   $$\operatorname{TV}(P,P')\le 2\sqrt{n\sum_i\bigl(\sqrt{p_i}-\sqrt{p'_i}\bigr)^2}.$$
--
--   Here $\operatorname{TV}$ is $\sup_A|P(A)-P'(A)|$. The bound follows from the Bhattacharyya coefficient $\sum_m\sqrt{\mathrm{Poi}(a)(m)\mathrm{Poi}(b)(m)}=e^{-(\sqrt a-\sqrt b)^2/2}$, which multiplies over independent coordinates. It compares Poisson observation laws whose intensities differ by small square-root distance, even when individual coordinates move by large relative amounts.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §9.2, the Poisson Hellinger bound used before display (20) (printed p.13, PDF p.14)

import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §9.2 (printed p.13 / PDF p.14): the Poisson Hellinger bound for product Poisson laws. -/
theorem sec9_poisson_hellinger {ι : Type} [Fintype ι] (n : ℝ) (p p' : ι → ℝ)
    (hn : 0 ≤ n) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) :
    MarkovChainCLT.tvDist (poissonExperiment n p) (poissonExperiment n p') ≤
      2 * Real.sqrt (n * ∑ i, (Real.sqrt (p i) - Real.sqrt (p' i))^2) := by
  sorry

end IdentityTesting39.ExactRadius
