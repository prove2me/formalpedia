-- Prove2me | Theorems.hex_39.hex_99.Thm_ReputationExit_regime_deterrence_monotone_strength
-- name    : ReputationExit.regime_deterrence_monotone_strength
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:17:18.953232+00:00
-- url     : https://prove2.me/theorems/39997aeb-e21d-550f-ab84-61043954337f
-- title:
--   Normal-normal regime game: deterrence by $c^*(0)$ is monotone in regime strength $\mu$
-- statement:
--   Stronger regimes deter whenever weaker ones do (Luo, *Reputation in the Shadow of Exit*, p. 6 and Section 5.2, p. 22).
--
--   **Setting.** This is the normal-normal regime game of footnote 21. Fix $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$. The noise is $\mathcal N(0,w)$ with $w>0$. For a mean strength $\mu\in(0,1)$ and a prior variance $\tau>0$, the regime strength is $\theta\sim\mathcal N(\mu,\tau)$, and $c^*_{\mu,\tau}(0)$ denotes the set of limit commitment actions as the noise vanishes.
--
--   **Statement.** Let $0<\mu\le\mu'<1$. Suppose that for some $\bar\tau>0$ every limit commitment action deters rebellion at the mean, i.e.
--
--   $$
--   \frac{1}{1+c^*}<\mu\qquad\text{for all }\tau\in(0,\bar\tau)\text{ and }c^*\in c^*_{\mu,\tau}(0).
--   $$
--
--   Then there is $\bar\tau'>0$ such that for all $\tau\in(0,\bar\tau')$, the set $c^*_{\mu',\tau}(0)$ is nonempty and every $c^*\in c^*_{\mu',\tau}(0)$ satisfies
--
--   $$
--   \frac{1}{1+c^*}<\mu'\quad\text{and}\quad c^*>0.
--   $$
--
--   This is a comparative static in regime strength, behind the source's remark that stronger regimes are more likely to be cruel. Successful deterrence through a positive punishment is inherited by every stronger regime.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, p. 6 ("stronger or more patient regimes are more likely to be cruel"); Section 5.2, p. 22 (Theorem 2 discussion: deterrence iff deterrence at the risk-dominant level on average); footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, p. 6 ("stronger ... regimes are more likely to be cruel") and Section 5.2, p. 22 (deterrence iff affordable deterrence at the mean), normal-normal game with κ'(0) = 0: if the limit commitment actions of a regime with mean strength μ deter rebellion for all small prior variances, then so do those of every stronger regime μ' ≥ μ, and its set c*(0) is nonempty with positive elements. -/
theorem regime_deterrence_monotone_strength (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (w : ℝ≥0) (hw : w ≠ 0)
    (mu mu' : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hmu' : mu' ∈ Set.Ioo (0 : ℝ) 1) (hle : mu ≤ mu')
    (hdet : ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
      ∀ c ∈ G.cstarZero, 1 / (1 + c) < mu) :
    ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G' : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu', gaussianPDFReal mu' τ.toNNReal, gaussianPDFReal 0 w⟩
      G'.cstarZero.Nonempty ∧ ∀ c ∈ G'.cstarZero, 1 / (1 + c) < mu' ∧ 0 < c := by sorry

end ReputationExit
