-- Prove2me | Theorems.hex_2e.hex_4f.Thm_ReputationExit_commitment_set_no_deterrence_normal_normal
-- name    : ReputationExit.commitment_set_no_deterrence_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:36:25.428208+00:00
-- url     : https://prove2.me/theorems/2e4fad0e-ee13-50c7-b4a1-876469a0a1d2
-- title:
--   Normal-normal game: without affordable deterrence at the mean, every $c\in c^*(\varsigma)$ has $\mu<\frac{1}{1+c}$ for small $\varsigma$
-- statement:
--   This is the version for $c^*(\varsigma)$ of the deterrence claim after Theorem 2 in Luo, *Reputation in the Shadow of Exit* (Section 5.2, pp. 21–22). The source asserts that "the same statement holds for $c^*(\varsigma)$" by continuity.
--
--   **Setting.** The game is the normal-normal regime-change game of footnote 21. Fix $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$. The regime strength is $\theta\sim\mathcal N(\mu,v)$ with $\mu\in(0,1)$ and $v>0$. Signals are $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$ and $w>0$. Let $c^*(\varsigma)$ be the set of lower Stackelberg actions of the $\varsigma$-game on $[0,\bar c]$.
--
--   **Statement.** Suppose the regime cannot afford to deter at the mean:
--
--   $$
--   \text{for all } c\in[0,\bar c]:\qquad \frac{1}{1+c}\le\mu\ \Longrightarrow\ \kappa(c)\ge1 .
--   $$
--
--   Then there is $\varsigma_0>0$ such that, for every $\varsigma\in(0,\varsigma_0)$, the set $c^*(\varsigma)$ is nonempty and
--
--   $$
--   \mu<\frac{1}{1+c}\qquad\text{for every } c\in c^*(\varsigma).
--   $$
--
--   So for small noise, every optimal commitment posture of the regime lies in the regime-failure case (2) of Theorem 2.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (definition of c*(0) and the continuity remark at the top of p. 22); footnotes 21-22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22, normal-normal game (footnote 21) with κ'(0) = 0: if no affordable action deters at the mean, then for all small noise `ς` the set c*(ς) is nonempty and every `c ∈ c*(ς)` satisfies `μ < 1/(1+c)` (the statement for c*(0) transferred to c*(ς), p. 22). -/
theorem commitment_set_no_deterrence_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hnodet : ∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0,
      (G.commitmentSet ς).Nonempty ∧ ∀ c ∈ G.commitmentSet ς, mu < 1 / (1 + c) := by sorry

end ReputationExit
