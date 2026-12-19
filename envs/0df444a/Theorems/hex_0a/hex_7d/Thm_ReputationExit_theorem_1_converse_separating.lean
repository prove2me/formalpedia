-- Prove2me | Theorems.hex_0a.hex_7d.Thm_ReputationExit_theorem_1_converse_separating
-- name    : ReputationExit.theorem_1_converse_separating
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:42:01.770542+00:00
-- url     : https://prove2.me/theorems/0a7d8c32-83f3-5cc7-b579-8f5d5cbaf386
-- title:
--   Theorem 1 converse, case IC fails at $\beta=0$: separating MPE keeps $\underline U^M$ below $V_*$ (given $\bar V_0<V_*$)
-- statement:
--   This is the **first case of the converse of Theorem 1** (Markov commitment) of Luo, *Reputation in the Shadow of Exit*: the case where $c^*$ incentive compatibility fails strictly at $\beta=0$ but holds at $\beta=1$. It is stated with the gap assumption $\bar V_0<V_*$.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1. Let $c^*$ be a lower Stackelberg action, $V_*$ the lower Stackelberg payoff and $\bar V_0$ the best static Nash payoff at the exit action $0$. Write $\mathrm{pay}(\alpha,c)=\mathbb E_\alpha[f(a,c)v(a,c)]$ and $\mathrm{surv}(\alpha,c)=\mathbb E_\alpha[f(a,c)]$. Assume:
--
--   1. **IC fails strictly at $\beta=0$:** for every $\alpha\in N(0)$,
--   $$\mathrm{pay}(\alpha,c^*)+\mathrm{surv}(\alpha,c^*)\,V_* < \mathrm{pay}(\alpha,0)+\mathrm{surv}(\alpha,0)\,\bar V_0;$$
--   2. **IC holds at $\beta=1$:** for every $\alpha\in N(c^*)$,
--   $$\mathrm{pay}(\alpha,0)+\mathrm{surv}(\alpha,0)\,\bar V_0 \le \mathrm{pay}(\alpha,c^*)+\mathrm{surv}(\alpha,c^*)\,V_*;$$
--   3. **gap:** $\bar V_0<V_*$.
--
--   Then there is $\varepsilon>0$ such that, for every prior $p=\mu_0(\omega_R)<1$ close enough to $1$, Markov perfect equilibria exist and
--   $$\underline U^M(p)\le V_*-\varepsilon .$$
--   In particular $\limsup_{p\uparrow 1}|\underline U^M(p)-V_*|>0$, which is the converse's conclusion in this case.
--
--   **Why the gap assumption.** Without $\bar V_0<V_*$ the converse can fail: when $\bar V_0=V_*$, the separating equilibrium pays exactly $V_*$. The unrestricted converse clause of `theorem_1_v2` was disproved by such an example (the chain-store game at a boundary parameter).
--
--   **Formalization Note** `upperStatic 1` is $\bar V_0$ and `lowerStackelberg 1` is $V_*$. The prior $p$ is the probability of the rational type, so the limit $p\uparrow1$ is `𝓝[<] 1`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Theorem 1 (Converse), first case, p. 32; with the added gap hypothesis upperStatic < lowerStackelberg

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Filter Set Topology

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), first case, p. 32, with the gap `\bar V_0 < V_*`. -/
theorem theorem_1_converse_separating {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar)
    (hfail0 : ∀ r ∈ G.toEnv.resp (PMF.pure G.toEnv.zero),
      G.toEnv.pay r cstar + G.toEnv.surv r cstar * G.toEnv.lowerStackelberg 1 <
        G.toEnv.pay r G.toEnv.zero + G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic 1)
    (hhold1 : ∀ r ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.pay r G.toEnv.zero + G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic 1 ≤
        G.toEnv.pay r cstar + G.toEnv.surv r cstar * G.toEnv.lowerStackelberg 1)
    (hgap : G.toEnv.upperStatic 1 < G.toEnv.lowerStackelberg 1) :
    ∃ ε > 0, ∀ᶠ p in 𝓝[<] (1 : ℝ), (G.toEnv.markovPayoffs cstar 1 p).Nonempty ∧
      G.toEnv.lowerMarkov cstar 1 p ≤ G.toEnv.lowerStackelberg 1 - ε := by sorry

end ReputationExit
