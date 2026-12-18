-- Prove2me | Theorems.hex_37.hex_41.Thm_ReputationExit_proposition_3_design_finite
-- name    : ReputationExit.proposition_3_design_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:12:05.337172+00:00
-- url     : https://prove2.me/theorems/374165b4-2f02-537c-b542-11de2e6cd30a
-- title:
--   Proposition 3, design of the exit probability, finite action set
-- statement:
--   Fix primitives $(C,u,v,\rho)$ with a **finite** long-run action set $C$, satisfying the standing assumptions and the two hypotheses of Proposition 3:
--
--   1. $0$ is the unique maximizer of $c\mapsto v(a,c)$ for every pure profile $a$;
--   2. for some $\hat c\in C$, the closures of $\bigcup_{\alpha\in N(0)}\operatorname{supp}\alpha$ and $\bigcup_{\alpha\in N(\hat c)}\operatorname{supp}\alpha$ are disjoint, and $\inf_{\alpha\in N(\hat c)}\mathbb E_\alpha v(\cdot,\hat c)>0$.
--
--   Then for all $M,\varepsilon>0$ there are $\xi>0$, a survival function $f'$ and an action $c^*\in C$ such that the game $G'$ with survival $f'$ has the following properties:
--
--   - $f'$ is continuous with values in $(0,1-\xi]$, and Assumption 1 holds;
--   - $c^*$ is a lower Stackelberg action of $G'$, it is strictly $c^*$-incentive compatible, and
--   $$V_*\ \ge\ M;$$
--   - for every $\varepsilon'>\varepsilon$ and all sufficiently small $\beta>0$, every $\alpha\in N(\beta c^*)$ satisfies
--   $$f'(\alpha,0)\,v(\alpha,0)+f'(\alpha,0)\,V_*\ <\ \varepsilon'.$$
--
--   This is the construction in the first paragraph of the proof of Proposition 3: $f(a)=\rho+(1-\xi-\rho)g(a)$ with an Urysohn separator $g$, $\xi$ small and then $\rho$ small. The last item is the paper's bound $\sup_{\alpha\in N(\beta c^*)}F(\alpha)(\bar v+V_*)\to\rho(\bar v+V_*)<\varepsilon$ as $\beta\to0$, which is the first-period payoff of the low equilibrium.
--
--   **Formalization Note** This is the variant of [the design step](p2m:theorem/461148e8-c65a-5074-b838-26e67fe2e4dd) with the extra hypothesis that $C$ is finite, under which a lower Stackelberg action (a maximizer of $c\mapsto\min_{\alpha\in N(c)}f v/(1-f)$) exists automatically, as the source assumes in footnote 11, p. 9.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 3, Appendix pp. 28-29 (first paragraph: construction of f, choice of xi and rho; limit sup F(alpha)(vbar+V_*) -> rho(vbar+V_*)); footnote 11 p. 9

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

namespace ReputationExit

open Filter Set Topology

theorem proposition_3_design_finite {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hUV : G.StandingUV) (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat)))
    (hfin : G.C.Finite) :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        ∀ ε' > ε, ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ α ∈ G'.toEnv.resp (G'.toEnv.binary β cstar),
          G'.toEnv.pay α G'.toEnv.zero +
            G'.toEnv.surv α G'.toEnv.zero * G'.toEnv.lowerStackelberg 1 < ε' := by sorry

end ReputationExit
