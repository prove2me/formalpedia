-- Prove2me | Theorems.hex_16.hex_0c.Thm_ReputationExit_proposition_5_normal_normal
-- name    : ReputationExit.proposition_5_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:22:31.430573+00:00
-- url     : https://prove2.me/theorems/160c5362-a932-50a1-aebf-8150fa8322c8
-- title:
--   Proposition 5 holds unconditionally in the normal-normal regime-change game
-- statement:
--   This is Proposition 5 of Luo, *Reputation in the Shadow of Exit* (pp. 20-21), in the corrected form of the milestone `ReputationExit.proposition_5_v2`, for the normal-normal information structure singled out in footnote 21 (p. 20). Here Assumption 3 is no longer a hypothesis: it holds automatically.
--
--   **Setting.** In the regime-change game of Section 5, let the regime strength be normal, $\theta\sim\mathcal N(\mu,v)$ with $v>0$ and $\mu\in(0,1)$. Let the noise be normal, $\varepsilon\sim\mathcal N(0,w)$ with $w>0$, so the signals are $x=\theta+\varsigma\varepsilon$. The cost $\kappa$ and the bound $\bar c$ are arbitrary. Fix costs $0<\underline c\le\bar c$.
--
--   **Statement.** There is $\tilde\varsigma>0$ such that for every $\varsigma\in(0,\tilde\varsigma)$ there are functions $x^*,\theta^*$ with:
--
--   1. for every $c\in[\underline c,\bar c]$, the cutoff strategy $\mathbf 1\{x<x^*(c)\}$ survives iterated deletion of strictly dominated strategies, and every surviving strategy equals it almost everywhere under the law of a signal;
--   2. $\theta^*$ is strictly decreasing on $[\underline c,\bar c]$;
--   3. for every $c\in[\underline c,\bar c]$ and every $\theta$: $\int\mathbf 1\{x<x^*(c)\}\,dF_{x\mid\theta}\ge\theta$ if and only if $\theta\le\theta^*(c)$.
--
--   So in the standard normal-normal global game of regime change, Proposition 5 holds unconditionally for all sufficiently precise signals.
--
--   **Formalization Note** The game is `⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩`. The conclusion is that of `proposition_5_v2` with the hypothesis `G.Assumption3 ς` removed.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Proposition 5, pp. 20-21, and footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set NNReal ProbabilityTheory

/-- Luo, arXiv:2404.18884v8, Proposition 5, pp. 20--21 (corrected form `proposition_5_v2`), for the normal-normal information structure of footnote 21, with Assumption 3 discharged. -/
theorem proposition_5_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt,
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by sorry

end ReputationExit
