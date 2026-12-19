-- Prove2me | Theorems.hex_19.hex_e1.Thm_ReputationExit_theorem_1_converse_mixing_discounted
-- name    : ReputationExit.theorem_1_converse_mixing_discounted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:59:49.631894+00:00
-- url     : https://prove2.me/theorems/19e102f8-5a36-5aa4-92c1-bee52786687d
-- title:
--   Theorem 1 converse, interior IC failure, discounted: binding belief and the mixing Markov equilibrium
-- statement:
--   This is the **second case of the converse of Theorem 1** of Luo, *Reputation in the Shadow of Exit*, proved at an arbitrary fixed discount factor $\delta\in(0,1]$ (the discounted model of Appendix B.3). This is the case where incentive compatibility holds strictly at $\beta=1$ but fails at some interior $\beta$.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1, with discount factor $\delta\in(0,1]$ and a lower Stackelberg action $c^*$ at $\delta$. Write:
--
--   - $V_*(\delta)$ for the lower Stackelberg payoff;
--   - $\bar V_0(\delta)$ for the best static Nash payoff at $0$;
--   - $\mathrm{pay}(\alpha,c)=\mathbb E_\alpha[f(a,c)v(a,c)]$ and $\mathrm{surv}(\alpha,c)=\mathbb E_\alpha[f(a,c)]$.
--
--   Define
--   $$g(\alpha)=\mathrm{pay}(\alpha,c^*)+\delta\,\mathrm{surv}(\alpha,c^*)\,V_*(\delta)-\big(\mathrm{pay}(\alpha,0)+\delta\,\mathrm{surv}(\alpha,0)\,\bar V_0(\delta)\big).$$
--   Assume:
--
--   1. $N(\beta c^*)$ is connected for every $\beta\in[0,1]$;
--   2. **IC holds strictly at $\beta=1$:** $g(\alpha)>0$ for every $\alpha\in N(c^*)$;
--   3. **IC fails at an interior belief:** $g(\alpha_0)\le0$ for some $\beta_0\in(0,1)$ and some $\alpha_0\in N(\beta_0c^*)$.
--
--   Then there are $\hat\beta\in(0,1)$ and $a\in N(\hat\beta c^*)$ with $g(a)=0$. Moreover, for every prior $\mu_0(\omega_R)\in(1-\hat\beta,1)$ there is a Markov perfect equilibrium of the $\delta$-discounted game whose payoff to the rational type is
--   $$\mathrm{pay}(a,0)+\delta\,\mathrm{surv}(a,0)\,\bar V_0(\delta).$$
--   In it:
--
--   - at the start the rational type mixes between $c^*$ and $0$ so that the short-run players face $\hat\beta c^*$, and play $a$;
--   - after $c^*$, commitment play continues, worth $V_*(\delta)$;
--   - after any other action, static Nash play at $0$ follows, worth $\bar V_0(\delta)$.
--
--   At $\delta=1$ this is [the undiscounted statement](p2m:theorem/13ec0a45-a71f-5984-b053-9fa0c96ddbca).
--
--   **Formalization Note** The paper's final step uses monotonicity to show this payoff is strictly below $V_*$. That comparison is not part of this statement.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Theorem 1 (Converse), second case, pp. 32-33, and Appendix B.3 (Definition B.1, Theorem 3), pp. 41-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), second case, pp. 32-33, at a fixed discount factor (Appendix B.3): the binding point and the mixing Markov equilibrium. -/
theorem theorem_1_converse_mixing_discounted {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction δ cstar) (hconn : G.ConnectedNash cstar)
    (hhold1 : ∀ r ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ) <
        G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ))
    (hfail : ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ G.toEnv.resp (G.toEnv.binary β cstar),
      G.toEnv.pay r cstar + δ * (G.toEnv.surv r cstar * G.toEnv.lowerStackelberg δ) ≤
        G.toEnv.pay r G.toEnv.zero + δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ)) :
    ∃ βh ∈ Set.Ioo (0 : ℝ) 1, ∃ a ∈ G.toEnv.resp (G.toEnv.binary βh cstar),
      G.toEnv.pay a cstar + δ * (G.toEnv.surv a cstar * G.toEnv.lowerStackelberg δ) =
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.upperStatic δ) ∧
      ∀ p ∈ Set.Ioo (1 - βh) 1,
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.upperStatic δ) ∈
          G.toEnv.markovPayoffs cstar δ p := by sorry

end ReputationExit
