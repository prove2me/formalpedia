-- Prove2me | Theorems.hex_22.hex_81.Thm_ReputationExit_chain_store_markov_refinement_comparison
-- name    : ReputationExit.chain_store_markov_refinement_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:46:38.49349+00:00
-- url     : https://prove2.me/theorems/2281bd79-701b-54f3-823c-ed0b7f1fd094
-- title:
--   Chain store: $K\le\overline U(1)$ but $\overline U^M(1)=\frac{2\varepsilon}{1-\varepsilon}<K=\underline U^M(p)$ for $p<1$
-- statement:
--   In the chain-store game, the Markov refinement exactly separates the complete-information game from the game with reputation (Luo, *Reputation in the Shadow of Exit*, Introduction, pp. 3–4, combining Propositions 1 and 2, p. 12, and Theorem 1, p. 14, in the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here $K=\frac{(1-\eta)(2-\delta)}{\eta}$ and $\bar\varepsilon=1-\frac2K$. There is no discounting, and the commitment type always fights. For a prior $p$ on the rational type, $\overline U(p)$ is the highest sequential equilibrium payoff, and $\underline U^M(p)$, $\overline U^M(p)$ are the lowest and highest Markov equilibrium payoffs of the rational incumbent.
--
--   **Statement.** If $\varepsilon<\bar\varepsilon$, then:
--
--   1. $K\le\overline U(1)$: under complete information, the Stackelberg payoff $K$ is attained in sequential equilibrium;
--   2. $\overline U^M(1)=\dfrac{2\varepsilon}{1-\varepsilon}$, and
--   3. $\dfrac{2\varepsilon}{1-\varepsilon}<K$: under complete information, no Markov equilibrium comes close to $K$;
--   4. $\underline U^M(p)=K$ for every $p\in(0,1)$: with any reputational incentive, every Markov equilibrium yields exactly the Stackelberg payoff.
--
--   This is the comparison drawn in the Introduction. Without reputation, Markov equilibrium cannot sustain the Stackelberg payoff even though it is a sequential equilibrium payoff (Propositions 1 and 2). With reputation, the Markov refinement selects exactly that payoff, which is strictly above the best complete-information Markov payoff (Theorem 1).
--
--   **Formalization Note.** `upperSeq`, `upperMarkov` and `lowerMarkov` are the supremum and infimum of the platform model's sequential and Markov equilibrium payoff sets at discount factor $1$; prior $1$ means complete information.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Introduction, pp. 3-4; Propositions 1 and 2, p. 12; Theorem 1, p. 14; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Introduction, pp. 3-4 ("In the complete information game, Markov equilibrium cannot sustain the Stackelberg payoff even when it is an equilibrium of the repeated game in general (Propositions 1 and 2). However, when the long-run player faces reputational incentives ... [it] selects a payoff ... strictly higher than their best Markov payoff in the complete information game"), in the undiscounted chain-store game of Section 4 with ε < ε̄: the Stackelberg payoff K is below the highest complete-information sequential equilibrium payoff, the best complete-information Markov payoff is 2ε/(1-ε) < K, and with reputation every prior p ∈ (0,1) gives lowest Markov payoff exactly K. -/
theorem chain_store_markov_refinement_comparison (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) :
    K δ η ≤ (game δ ε η).toEnv.upperSeq (fight δ ε η) 1 1 ∧
      (game δ ε η).toEnv.upperMarkov (fight δ ε η) 1 1 = 2 * ε / (1 - ε) ∧
      2 * ε / (1 - ε) < K δ η ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η := by sorry

end ReputationExit
