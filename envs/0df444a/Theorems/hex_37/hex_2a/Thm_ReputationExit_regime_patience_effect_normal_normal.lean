-- Prove2me | Theorems.hex_37.hex_2a.Thm_ReputationExit_regime_patience_effect_normal_normal
-- name    : ReputationExit.regime_patience_effect_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:57:55.402503+00:00
-- url     : https://prove2.me/theorems/372ae16e-4ccb-5f81-8b39-ba7c768ef9ca
-- title:
--   Normal-normal regime game: Stackelberg punishments increase with patience
-- statement:
--   The patience effect for the normal-normal regime game (Luo, *Reputation in the Shadow of Exit*, Appendix B.2, p. 41; footnote 21, p. 20).
--
--   **Setting.** The regime strength is $\theta\sim\mathcal N(\mu,v)$ with $\mu\in(0,1)$ and $v>0$. Signals are $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$ and $w>0$. The regime chooses a punishment from $C=\{0\}\cup[c_{lo},c_{hi}]$ with $0<c_{lo}\le c_{hi}$, at cost $\kappa(c)$, where $\kappa\le1$ on $C$ and $\kappa$ is continuous on $[c_{lo},c_{hi}]$. Let $c^*_\delta(\varsigma)\subseteq C$ be the set of lower Stackelberg actions at noise $\varsigma$ and discount factor $\delta$.
--
--   **Statement.** There is $\bar\varsigma>0$ such that for every $\varsigma\in(0,\bar\varsigma)$:
--
--   1. for every $\delta\in(0,1)$, the set $c^*_\delta(\varsigma)$ has a largest and a smallest element;
--   2. for $0<\delta_1\le\delta_2<1$, $c^*_{\delta_1}(\varsigma)\le_{\mathrm{sso}}c^*_{\delta_2}(\varsigma)$ in the strong set order, and
--
--   $$
--   \sup c^*_{\delta_1}(\varsigma)\le\sup c^*_{\delta_2}(\varsigma),\qquad \inf c^*_{\delta_1}(\varsigma)\le\inf c^*_{\delta_2}(\varsigma).
--   $$
--
--   Unlike the general versions, no regularity assumption remains: Assumption 3 holds at every noise level in the normal-normal game, and the Gaussian prior is Lipschitz with a smooth logarithm. The result is the paper's statement that a regime fending off a coordinated attack invests more in survival when it is more patient, for the information structure used in the paper's examples.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix B.2, p. 41 (paragraph after Proposition B.1); footnote 21, p. 20 (normal-normal information structure)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Appendix B.2, p. 41 ("a regime seeking to fend off a coordinated attack will invest more in survival when they are more patient"), in the normal-normal game of footnote 21 (p. 20), with punishments in `{0} ∪ [clo, chi]`, κ ≤ 1 there and κ continuous on [clo, chi]: for all small noise levels, the lower Stackelberg sets are increasing in δ in the strong set order, and their largest and smallest elements exist and are nondecreasing in δ. -/
theorem regime_patience_effect_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), kappa c ≤ 1)
    (hκc : ContinuousOn kappa (Set.Icc clo chi)) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)) ∧
        IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ))) ∧
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
        StrongSetLE ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁)
          ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) ∧
        sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) ∧
        sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) := by sorry

end ReputationExit
