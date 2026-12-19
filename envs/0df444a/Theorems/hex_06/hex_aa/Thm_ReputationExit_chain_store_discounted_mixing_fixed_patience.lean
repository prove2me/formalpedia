-- Prove2me | Theorems.hex_06.hex_aa.Thm_ReputationExit_chain_store_discounted_mixing_fixed_patience
-- name    : ReputationExit.chain_store_discounted_mixing_fixed_patience
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:48:25.024986+00:00
-- url     : https://prove2.me/theorems/06aa944d-afe8-51a4-b164-216ed582e7b9
-- title:
--   Discounted chain store, Fight enforceable only against staying out: a Markov equilibrium pays below $PF(d)$
-- statement:
--   This is the mixing branch of the converse of Theorem 1 in the chain store, at a fixed discount factor. When Fight deters staying-out entrants but cannot survive actual entry, some Markov equilibrium falls strictly short of the commitment payoff for every prior near $1$ (Luo, *Reputation in the Shadow of Exit*, proof of Theorem 1 (converse), second case, pp. 32–33, discounted form of Appendix B.3, p. 42, in the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at $d\in(0,1]$, and the commitment type always fights. Write
--   $$
--   V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},\qquad PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)}
--   $$
--   for the values of accommodating forever (entrants enter) and of fighting forever (entrants stay out). For a prior $p$ on the rational type, $\mathcal M_d(p)$ is the set of rational-type payoffs of Markov perfect equilibria at discount factor $d$.
--
--   **Statement.** Assume:
--
--   1. $V_0(d)\le PF(d)$, so Fight is a Stackelberg action and $V_*(d)=PF(d)$;
--   2. $(2-\eta)+d\big(1-\frac\eta2\big)V_0(d)<PF(d)$, so Fight is strictly enforceable when entrants stay out;
--   3. $d\varepsilon\,PF(d)\le V_0(d)$, so Fight is not enforceable when entrants enter.
--
--   Then there is $p_0<1$ such that for every $p\in(p_0,1)$ some $v\in\mathcal M_d(p)$ satisfies
--   $$
--   v<PF(d).
--   $$
--
--   The equilibrium behind the statement has the rational type mixing so that the entrant is indifferent. Its value is $PF(d)-x\,PF(d)(1-d\varepsilon)$, with $x>0$ the entry probability.
--
--   **Formalization Note.** `markovPayoffs (fight δ ε η) d p` is $\mathcal M_d(p)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (converse), p. 15, and its proof, second case, pp. 32-33; Appendix B.3, Theorem 3, p. 42; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), second case, pp. 32-33, at a fixed discount factor (Appendix B.3, p. 42), applied to the chain-store game of Section 4 (Tables 1-2, p. 18): if at discount factor d ∈ (0,1] Fight is a Stackelberg action, strictly enforceable against staying out but not against entry, then for every prior p close enough to 1 some Markov equilibrium pays strictly less than PF(d). -/
theorem chain_store_discounted_mixing_fixed_patience (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hstack : 2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (hhold : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) <
      (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (hentry : d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) ≤ 2 * ε / (1 - d * ε)) :
    ∃ p0 < 1, ∀ p ∈ Set.Ioo p0 1,
      ∃ v ∈ (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p,
        v < (1 - η) * (2 - δ) / (1 - d * (1 - η)) := by sorry

end ReputationExit
