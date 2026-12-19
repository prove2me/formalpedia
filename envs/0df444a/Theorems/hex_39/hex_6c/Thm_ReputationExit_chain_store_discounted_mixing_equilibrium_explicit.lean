-- Prove2me | Theorems.hex_39.hex_6c.Thm_ReputationExit_chain_store_discounted_mixing_equilibrium_explicit
-- name    : ReputationExit.chain_store_discounted_mixing_equilibrium_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:17:00.787472+00:00
-- url     : https://prove2.me/theorems/396cfaf9-65ff-57af-9ebc-b2ca22adfaaa
-- title:
--   Chain store at fixed $d$: closed-form mixing Markov equilibrium payoff $x^*V+(1-x^*)D<PF(d)$
-- statement:
--   At a fixed discount factor, the chain store's mixing Markov equilibrium has a closed form: the indifference condition of the rational incumbent determines the entry probability, and the equilibrium payoff is an explicit convex combination of the separating and stay-out continuation values (Luo, *Reputation in the Shadow of Exit*, proof of the converse of Theorem 1, second case, pp. 32-33, in the discounted form of Appendix B.3, p. 42; entrant best reply from the proof of Proposition 4, p. 34; chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. Fix a discount factor $d\in(0,1]$ and write
--   $$
--   PF=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\qquad V=\frac{2\varepsilon}{1-d\varepsilon},\qquad D=(2-\eta)+d\Big(1-\frac\eta2\Big)V .
--   $$
--   Here $PF$ is the commitment payoff of Fight, $V$ is the static Nash payoff, and $D$ is the payoff from accommodating once when the entrant stays out and receiving $V$ afterwards.
--
--   **Statement.** Suppose
--   $$
--   V\le PF,\qquad D<PF,\qquad d\varepsilon\,PF<V,
--   $$
--   that is: Fight is a Stackelberg action, Fight is strictly enforceable against staying out, and it fails strictly against entry. Let
--   $$
--   x^*=\frac{PF-D}{(V-d\varepsilon PF)+(PF-D)} .
--   $$
--   Then:
--
--   1. $0<x^*<1$;
--   2. $PF-x^*PF(1-d\varepsilon)=x^*V+(1-x^*)D$;
--   3. this common value is strictly below $PF$;
--   4. for every prior $p\in(\frac12,1)$ on the rational type, it is a Markov equilibrium payoff at discount factor $d$ with commitment type Fight.
--
--   At the initial history the entrant enters with probability $x^*$, which makes the rational incumbent indifferent between Fight and Accommodate. The posterior on Fight is $\frac12$, which makes the entrant indifferent and is feasible exactly when $p>\frac12$. At $d=1$ this reduces to the undiscounted closed form $K-x^*K(1-\varepsilon)$.
--
--   **Formalization Note.** $PF$, $V$ and $D$ are written inline, and $x^*$ is introduced with a local `let`. `markovPayoffs (fight δ ε η) d p` is the set of Markov equilibrium payoffs at discount factor $d$ and prior $p$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, proof of Theorem 1 (converse), second case, pp. 32-33; Supplemental Appendix B.3, p. 42 (discounted version); proof of Proposition 4, p. 34 (entrant best reply); Section 4, p. 18 (Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), second case, pp. 32-33, in the discounted form of Appendix B.3 (p. 42), with the entrant's best reply N(βF) from the proof of Proposition 4 (p. 34), in the chain-store game of Section 4 (Tables 1-2, p. 18): at a fixed d ∈ (0,1] with PF(d) ≥ V(d) = 2ε/(1-dε), D(d) = (2-η) + d(1-η/2)V(d) < PF(d) and dε·PF(d) < V(d), the indifference condition pins down the entry probability x* = (PF - D)/((V - dε PF) + (PF - D)) ∈ (0,1); the value PF - x* PF (1-dε) = x* V + (1-x*) D is below PF(d) and is a Markov equilibrium payoff at d for every prior p ∈ (1/2,1). -/
theorem chain_store_discounted_mixing_equilibrium_explicit (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hstack : 2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (hhold : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) <
      (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (hentry : d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) < 2 * ε / (1 - d * ε)) :
    let x := (((1 - η) * (2 - δ) / (1 - d * (1 - η))) - ((2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)))) / (((2 * ε / (1 - d * ε)) - d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) + (((1 - η) * (2 - δ) / (1 - d * (1 - η))) - ((2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)))))
    0 < x ∧ x < 1 ∧
      ((1 - η) * (2 - δ) / (1 - d * (1 - η))) - x * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) * (1 - d * ε) = x * (2 * ε / (1 - d * ε)) + (1 - x) * ((2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε))) ∧
      ((1 - η) * (2 - δ) / (1 - d * (1 - η))) - x * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) * (1 - d * ε) < ((1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
      ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1,
        ((1 - η) * (2 - δ) / (1 - d * (1 - η))) - x * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) * (1 - d * ε) ∈ (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p := by sorry

end ReputationExit
