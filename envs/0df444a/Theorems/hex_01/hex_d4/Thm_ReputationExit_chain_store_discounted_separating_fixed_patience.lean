-- Prove2me | Theorems.hex_01.hex_d4.Thm_ReputationExit_chain_store_discounted_separating_fixed_patience
-- name    : ReputationExit.chain_store_discounted_separating_fixed_patience
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:53:11.490977+00:00
-- url     : https://prove2.me/theorems/01d4aee5-6bed-5f9a-8f74-a30e6b6fa80b
-- title:
--   Discounted chain store, Fight not enforceable against entry: Markov payoffs stay uniformly below $PF(d)$
-- statement:
--   This is the separating branch of the converse of Theorem 1 in the chain store, at a fixed discount factor. When Fight cannot survive actual entry, the worst Markov equilibrium payoff stays a uniform distance below the commitment payoff for all priors near $1$ (Luo, *Reputation in the Shadow of Exit*, proof of Theorem 1 (converse), first case, p. 32, discounted form of Appendix B.3, p. 42, in the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at $d\in(0,1]$, and the commitment type always fights. Write
--   $$
--   V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},\qquad PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)} .
--   $$
--   For a prior $p$ on the rational type, $\mathcal M_d(p)$ is the set of rational-type payoffs of Markov perfect equilibria at discount factor $d$, and $\underline U^M_d(p)=\inf\mathcal M_d(p)$.
--
--   **Statement.** Assume:
--
--   1. $V_0(d)<PF(d)$, so the commitment payoff strictly exceeds the static payoff and $V_*(d)=PF(d)$;
--   2. $(2-\eta)+d\big(1-\frac\eta2\big)V_0(d)\le PF(d)$, so Fight is weakly enforceable when entrants stay out;
--   3. $d\varepsilon\,PF(d)<V_0(d)$, so against entry, accommodating forever strictly beats fighting once and then earning $PF(d)$.
--
--   Then there is $e>0$ such that, for every prior $p<1$ close enough to $1$, $\mathcal M_d(p)\ne\varnothing$ and
--   $$
--   \underline U^M_d(p)\le PF(d)-e .
--   $$
--
--   At $d=1$ this is the undiscounted separating converse, with $PF(1)=K$.
--
--   **Formalization Note.** `markovPayoffs (fight δ ε η) d p` is $\mathcal M_d(p)$ and `lowerMarkov (fight δ ε η) d p` is its infimum. The limit $p\to1^-$ is the filter `𝓝[<] 1`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (converse), p. 15, and its proof, first case, p. 32; Appendix B.3, Theorem 3, p. 42; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore Filter Topology

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), first case, p. 32, at a fixed discount factor (Appendix B.3, p. 42), applied to the chain-store game of Section 4 (Tables 1-2, p. 18): if at discount factor d ∈ (0,1] the static payoff is strictly below PF(d), Fight is weakly enforceable against staying out and strictly not enforceable against entry, then for some e > 0 and all priors p close enough to 1 Markov equilibria exist and the lowest Markov payoff is at most PF(d) - e. -/
theorem chain_store_discounted_separating_fixed_patience (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hgap : 2 * ε / (1 - d * ε) < (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (hhold : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) ≤
      (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (hentry : d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) < 2 * ε / (1 - d * ε)) :
    ∃ e > 0, ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p ≤
        (1 - η) * (2 - δ) / (1 - d * (1 - η)) - e := by sorry

end ReputationExit
