-- Prove2me | Theorems.hex_28.hex_33.Thm_ReputationExit_assumption_3_normal_normal
-- name    : ReputationExit.assumption_3_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:20:39.041029+00:00
-- url     : https://prove2.me/theorems/2833a551-16f6-5a39-af59-687d51c5de57
-- title:
--   Footnote 21: normal-normal information structures satisfy Assumption 3
-- statement:
--   This formalizes footnote 21 of Luo, *Reputation in the Shadow of Exit* (p. 20), attached to the sentence that the smoothness conditions of Assumption 3 "generalize known conditions standard in the global games literature": "I am not aware of a global games setting studied in the literature that does not satisfy these assumptions; for example it nests normal-normal information structures."
--
--   **Setting.** In the regime-change game of Section 5, let the strength of the regime be normal, $\theta\sim\mathcal N(\mu,v)$ with $v>0$ and $\mu\in(0,1)$. Let the noise be normal, $\varepsilon\sim\mathcal N(0,w)$ with $w>0$, so a dissident's signal is $x=\theta+\varsigma\varepsilon$ with $\varsigma>0$. The cost function $\kappa$ and the bound $\bar c$ are arbitrary.
--
--   **Statement.** For every noise level $\varsigma>0$, Assumption 3 (Informational Regularity) holds:
--
--   1. $F_\varepsilon$ and $P_\theta$ have strictly positive, bounded, continuous densities integrating to one; $F_\varepsilon$ is symmetric around $0$, and $P_\theta$ is symmetric around $\mu\in(0,1)$;
--   2. the first-order belief $F_\theta(\cdot\mid x)$ has a strictly positive differentiable density, and $F_\theta(\theta\mid x)$ is decreasing in the signal $x$;
--   3. the second-order belief $F_x(\cdot\mid x)$ about another dissident's signal has a strictly positive differentiable density, and $F_x(x'\mid x)$ is decreasing in $x$.
--
--   In particular, Assumption 3 is satisfiable. The results of Section 5 that assume it (Proposition 5, Theorem 2 and their supporting lemmas) are therefore not vacuous, and they apply to the normal-normal model that is standard in global games of regime change.
--
--   **Formalization Note** The regime game is built with prior density `gaussianPDFReal mu v` and noise density `gaussianPDFReal 0 w`; the remaining fields (the cost and its bound) are unconstrained.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Assumption 3 and footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open NNReal ProbabilityTheory

/-- Luo, arXiv:2404.18884v8, footnote 21, p. 20: Assumption 3 "nests normal-normal information structures". -/
theorem assumption_3_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) (ς : ℝ) (hς : 0 < ς) :
    (⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩ : RegimeGame).Assumption3 ς := by sorry

end ReputationExit
