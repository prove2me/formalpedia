-- Prove2me | Theorems.hex_27.hex_39.Thm_ReputationExit_theorem_2_normal_normal_smooth_cost
-- name    : ReputationExit.theorem_2_normal_normal_smooth_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:43:59.022428+00:00
-- url     : https://prove2.me/theorems/273942a9-33ed-56e1-b478-0297a54f8645
-- title:
--   Theorem 2 in the normal-normal game without $c^*\neq0$, assuming $\kappa'(0)=0$
-- statement:
--   This is Theorem 2 of Luo, *Reputation in the Shadow of Exit* (p. 22), in the normal-normal model, with the standing assumption $c^*\neq0$ replaced by the regularity condition of footnote 22. On p. 22 the source says: "I also assume by fiat that $c^*\neq0$ ... This assumption can be derived by putting mild regularity conditions on $\kappa$, for example that $\kappa'(0)=0$."
--
--   **Setting.** Fix the cost $\kappa$: continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and
--   $$\kappa'(0)=0.$$
--   Fix a mean strength $\mu\in(0,1)$, a noise variance $w>0$ and any real number $c^*$. For a variance $\tau>0$, the regime strength is $\theta\sim\mathcal N(\mu,\tau)$ and a dissident's signal is $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$.
--
--   **Statement.** For all $\eta>0$ there are $\bar\tau>0$ and $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\to0$ such that the following holds. Take any $\tau\in(0,\bar\tau)$ and $\varsigma\in(0,\bar\varsigma(\tau))$ with $c^*\in c^*(0)$. Then the reputation game with $C=\{0,c^*\}$, types $\{\omega_R,\omega_{c^*}\}$ and any prior $\mu_0(\omega_R)\in(0,1)$ satisfies:
--
--   1. if $\frac1{1+c^*}<\mu$: Markov perfect equilibria exist, $\underline U^M=V^*$, and every short-run reply $a^*(c^*)\in N(c^*)$ (there is one) has $f(a^*(c^*))>1-\eta$;
--   2. if $\frac1{1+c^*}>\mu$: sequential and Markov perfect equilibria exist and $\max\{\underline U,\bar U^M\}<\eta$.
--
--   Compared with the general goal `theorem_2`, the hypothesis $c^*\neq0$ is gone. Under $\kappa'(0)=0$ every element of $c^*(0)$ is nonzero, so the theorem applies to every limit commitment action. The informational side conditions (Assumption 3, integrability, $\operatorname{var}(\theta)=\tau$) are also gone, because they hold automatically in the normal-normal model.
--
--   **Formalization Note** The conclusion is copied from `ReputationExit.theorem_2`, with the game `⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩`. The hypothesis `hcstar : cstar ≠ 0` is replaced by `hκ' : HasDerivAt kappa 0 0`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, Theorem 2 and footnote 22, p. 22; footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open Filter MeasureTheory Set Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Theorem 2, p. 22, in the normal-normal model of footnote 21, with the assumption `c* ≠ 0` (imposed "by fiat" on p. 22) replaced by the regularity condition `κ'(0) = 0` of footnote 22. -/
theorem theorem_2_normal_normal_smooth_cost (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by sorry

end ReputationExit
