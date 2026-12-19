-- Prove2me | Theorems.hex_13.hex_ec.Thm_ReputationExit_theorem_1_converse_mixing
-- name    : ReputationExit.theorem_1_converse_mixing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:57:01.473601+00:00
-- url     : https://prove2.me/theorems/13ec0a45-a71f-5984-b053-9fa0c96ddbca
-- title:
--   Theorem 1 converse, interior IC failure: binding belief and the mixing Markov equilibrium
-- statement:
--   This is the **second case of the converse of Theorem 1** (Markov commitment) of Luo, *Reputation in the Shadow of Exit*: incentive compatibility holds strictly at $\beta=1$ but fails at some interior $\beta$. The paper shows that the long-run player then becomes exactly indifferent at some belief level, and builds a Markov equilibrium in which the rational type *mixes* at the first history.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1, with a lower Stackelberg action $c^*$. Write $V_*$ for the lower Stackelberg payoff, $\bar V_0$ for the best static Nash payoff at $0$, $\mathrm{pay}(\alpha,c)=\mathbb E_\alpha[f(a,c)v(a,c)]$ and $\mathrm{surv}(\alpha,c)=\mathbb E_\alpha[f(a,c)]$. Let
--   $$g(\alpha)=\mathrm{pay}(\alpha,c^*)+\mathrm{surv}(\alpha,c^*)\,V_*-\big(\mathrm{pay}(\alpha,0)+\mathrm{surv}(\alpha,0)\,\bar V_0\big).$$
--   Assume:
--
--   1. $N(\beta c^*)$ is connected for every $\beta\in[0,1]$;
--   2. **IC holds strictly at $\beta=1$:** $g(\alpha)>0$ for every $\alpha\in N(c^*)$;
--   3. **IC fails at an interior belief:** $g(\alpha_0)\le0$ for some $\beta_0\in(0,1)$ and some $\alpha_0\in N(\beta_0c^*)$.
--
--   Then there are $\hat\beta\in(0,1)$ and $a\in N(\hat\beta c^*)$ with $g(a)=0$, i.e.
--   $$f(a,0)\big[v(a,0)+\bar V_0\big]=f(a,c^*)\big[v(a,c^*)+V_*\big].$$
--   Moreover, for every prior $\mu_0(\omega_R)\in(1-\hat\beta,1)$ there is a Markov perfect equilibrium whose payoff to the rational type is $\mathrm{pay}(a,0)+\mathrm{surv}(a,0)\bar V_0$. In it:
--   - at the start the rational type mixes between $c^*$ and $0$ so that the short-run players face $\hat\beta c^*$, and play $a$;
--   - after $c^*$, commitment play continues, worth $V_*$;
--   - after any other action, static Nash play at $0$ follows, worth $\bar V_0$.
--
--   **Formalization Note** The paper concludes by using monotonicity of the game to show this payoff is strictly below $V_*$. That final comparison is not part of this statement.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Theorem 1 (Converse), second case, pp. 32-33 (definition of phi and beta-hat, and the equilibrium items (1)-(3))

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), second case, pp. 32-33: the binding point and the mixing Markov equilibrium. -/
theorem theorem_1_converse_mixing {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar) (hconn : G.ConnectedNash cstar)
    (hhold1 : ∀ r ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.pay r G.toEnv.zero + G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic 1 <
        G.toEnv.pay r cstar + G.toEnv.surv r cstar * G.toEnv.lowerStackelberg 1)
    (hfail : ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ G.toEnv.resp (G.toEnv.binary β cstar),
      G.toEnv.pay r cstar + G.toEnv.surv r cstar * G.toEnv.lowerStackelberg 1 ≤
        G.toEnv.pay r G.toEnv.zero + G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic 1) :
    ∃ βh ∈ Set.Ioo (0 : ℝ) 1, ∃ a ∈ G.toEnv.resp (G.toEnv.binary βh cstar),
      G.toEnv.pay a cstar + G.toEnv.surv a cstar * G.toEnv.lowerStackelberg 1 =
        G.toEnv.pay a G.toEnv.zero + G.toEnv.surv a G.toEnv.zero * G.toEnv.upperStatic 1 ∧
      ∀ p ∈ Set.Ioo (1 - βh) 1,
        G.toEnv.pay a G.toEnv.zero + G.toEnv.surv a G.toEnv.zero * G.toEnv.upperStatic 1 ∈
          G.toEnv.markovPayoffs cstar 1 p := by sorry

end ReputationExit
