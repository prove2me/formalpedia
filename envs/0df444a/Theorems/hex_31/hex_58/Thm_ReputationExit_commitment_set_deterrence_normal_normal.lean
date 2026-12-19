-- Prove2me | Theorems.hex_31.hex_58.Thm_ReputationExit_commitment_set_deterrence_normal_normal
-- name    : ReputationExit.commitment_set_deterrence_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:42:12.063751+00:00
-- url     : https://prove2.me/theorems/315853ed-d559-5aaf-aba2-eeb3b664143f
-- title:
--   Normal-normal game: affordable deterrence at the mean puts every $c\in c^*(\varsigma)$ in case (1) of Theorem 2
-- statement:
--   This is the version for $c^*(\varsigma)$ of the deterrence half of the discussion after Theorem 2 in Luo, *Reputation in the Shadow of Exit* (Section 5.2, pp. 21–22). The source says the statements for $c^*\in c^*(0)$ also hold for $c^*(\varsigma)$ "by continuity of the problem in parameters".
--
--   **Setting.** The game is the normal-normal regime-change game of footnote 21. Fix $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$. The strength is $\theta\sim\mathcal N(\mu,\tau)$ with $\mu\in(0,1)$. Signals are $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$ and $w>0$. Let $c^*(\varsigma)$ be the set of lower Stackelberg actions of the $\varsigma$-game on $[0,\bar c]$.
--
--   **Statement.** Suppose some affordable action deters at the mean: there is $c_1\in[0,\bar c]$ with
--
--   $$
--   \frac1{1+c_1}<\mu\qquad\text{and}\qquad\kappa(c_1)<1 .
--   $$
--
--   Then there is $\bar\tau>0$ such that, for every $\tau\in(0,\bar\tau)$, there is $\varsigma_0>0$ with the following property. For every $\varsigma\in(0,\varsigma_0)$, the set $c^*(\varsigma)$ is nonempty and
--
--   $$
--   c>0\quad\text{and}\quad\frac1{1+c}<\mu\qquad\text{for every } c\in c^*(\varsigma).
--   $$
--
--   So when variance and noise are small, every optimal commitment posture is costly and deters at the risk-dominant level on average. This is the survival case (1) of Theorem 2. Together with [the no-deterrence counterpart](p2m:theorem/2e4fad0e-ee13-50c7-b4a1-876469a0a1d2), it gives the source's dichotomy for $c^*(\varsigma)$ itself.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (continuity remark at the top of p. 22; discussion after Theorem 2); footnotes 21-22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22, normal-normal game (footnote 21) with κ'(0) = 0: when some affordable action `c1` (κ(c1) < 1) deters at the mean (`1/(1+c1) < μ`), then for every small prior variance τ and all small noise ς, the set c*(ς) is nonempty and each `c ∈ c*(ς)` is positive with `1/(1+c) < μ` (case (1) of Theorem 2, transferred from c*(0) to c*(ς) as on p. 22). -/
theorem commitment_set_deterrence_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0)
    (c1 : ℝ) (hc1 : c1 ∈ Set.Icc 0 cmax) (hc1μ : 1 / (1 + c1) < mu) (hκ1 : kappa c1 < 1) :
    ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
      ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0,
        (G.commitmentSet ς).Nonempty ∧ ∀ c ∈ G.commitmentSet ς, 1 / (1 + c) < mu ∧ 0 < c := by sorry

end ReputationExit
