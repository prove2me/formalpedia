-- Prove2me | Theorems.hex_44.hex_3b.Thm_ReputationExit_regime_no_deterrence_monotone_strength
-- name    : ReputationExit.regime_no_deterrence_monotone_strength
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:19:54.699+00:00
-- url     : https://prove2.me/theorems/443bcc04-9877-52f3-9796-aa4ea81f94f7
-- title:
--   Normal-normal regime game: failure to deter is inherited by weaker regimes
-- statement:
--   Weaker regimes fail to deter whenever stronger ones do (Luo, *Reputation in the Shadow of Exit*, p. 6 and Section 5.2, p. 22).
--
--   **Setting.** This is the normal-normal regime game of footnote 21. Fix $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$. The noise is $\mathcal N(0,w)$ with $w>0$. For a mean strength $\mu\in(0,1)$ and a prior variance $v>0$, the regime strength is $\theta\sim\mathcal N(\mu,v)$, and $c^*_{\mu,v}(0)$ denotes the set of limit commitment actions as the noise vanishes.
--
--   **Statement.** Let $0<\mu<\mu'<1$. Suppose that for some $\bar\tau>0$ no limit commitment action of the stronger regime deters at its mean:
--
--   $$
--   \mu'\le\frac{1}{1+c^*}\qquad\text{for all }\tau\in(0,\bar\tau)\text{ and }c^*\in c^*_{\mu',\tau}(0).
--   $$
--
--   Then for every prior variance $v>0$, the set $c^*_{\mu,v}(0)$ is nonempty and
--
--   $$
--   \mu<\frac{1}{1+c^*}\qquad\text{for every }c^*\in c^*_{\mu,v}(0).
--   $$
--
--   Together with the companion result for successful deterrence, this shows that deterrence through the limit commitment action is monotone in regime strength. Failure to deter is inherited by every strictly weaker regime, at every prior variance.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, p. 6 ("stronger or more patient regimes are more likely to be cruel"); Section 5.2, p. 22 (Theorem 2 discussion); footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, p. 6 and Section 5.2, p. 22, normal-normal game with κ'(0) = 0: if the limit commitment actions of a regime with mean strength μ' fail to deter rebellion at the mean for all small prior variances, then every strictly weaker regime μ < μ' fails to deter for every prior variance: c*(0) is nonempty and every c* ∈ c*(0) has μ < 1/(1+c*). -/
theorem regime_no_deterrence_monotone_strength (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (w : ℝ≥0) (hw : w ≠ 0)
    (mu mu' : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hmu' : mu' ∈ Set.Ioo (0 : ℝ) 1) (hlt : mu < mu')
    (hfail : ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G' : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu', gaussianPDFReal mu' τ.toNNReal, gaussianPDFReal 0 w⟩
      ∀ c ∈ G'.cstarZero, mu' ≤ 1 / (1 + c))
    (v : ℝ≥0) (hv : v ≠ 0) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    G.cstarZero.Nonempty ∧ ∀ c ∈ G.cstarZero, mu < 1 / (1 + c) := by sorry

end ReputationExit
