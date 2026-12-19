-- Prove2me | Theorems.hex_01.hex_1e.Thm_ReputationExit_chain_store_discounted_reputation_premium
-- name    : ReputationExit.chain_store_discounted_reputation_premium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:49:57.847299+00:00
-- url     : https://prove2.me/theorems/011ebb86-f0d2-543f-86d3-36e07cef532c
-- title:
--   Discounted chain store: for $d$ near $1$, $\overline U^M(d,1)=\frac{2\varepsilon}{1-d\varepsilon}<\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)}=\underline U^M(d,p)$
-- statement:
--   In the discounted chain-store game, reputation lifts the incumbent's Markov payoff from the accommodation value to the fighting value, and does so exactly at every prior (Luo, *Reputation in the Shadow of Exit*, discussion of Theorem 1, p. 15, at a fixed discount factor as in Supplemental Appendix B.3, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here $K=\frac{(1-\eta)(2-\delta)}{\eta}$ and $\bar\varepsilon=1-\frac2K$. The incumbent discounts by $d$. The commitment type always plays Fight ($c^*=1$), and the prior probability of the rational type is $p=\mu_0(\omega_R)$. Write $\underline U^M(d,p)$ and $\overline U^M(d,p)$ for the lowest and highest Markov equilibrium payoffs of the rational incumbent.
--
--   **Statement.** If $\varepsilon<\bar\varepsilon$, there is $\underline d<1$ such that for every $d\in(\underline d,1)$ and every $p\in(0,1)$:
--
--   1. $\overline U^M(d,1)=\dfrac{2\varepsilon}{1-d\varepsilon}$;
--   2. $\underline U^M(d,p)=\dfrac{(1-\eta)(2-\delta)}{1-d(1-\eta)}$;
--   3. $\dfrac{2\varepsilon}{1-d\varepsilon}<\dfrac{(1-\eta)(2-\delta)}{1-d(1-\eta)}$.
--
--   Without reputation ($p=1$), the best Markov payoff is the value of accommodating forever (Proposition 2). With any positive probability of the committed type, even the worst Markov payoff is the value of fighting forever, the Stackelberg payoff $V_*(d)$. The gap is strict, and as $d\to1$ it tends to $K-\frac{2\varepsilon}{1-\varepsilon}>0$.
--
--   **Formalization Note.** `upperMarkov` and `lowerMarkov` are the supremum and infimum of the platform model's Markov equilibrium payoff set at the given discount factor and prior; `fight δ ε η` is the incumbent action $1$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 and its discussion, pp. 14-15; Proposition 2, p. 12; Supplemental Appendix B.3 (fixed discount factor, Definition B.1); Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, discussion of Theorem 1, p. 15 ("relative to Proposition 2 the long-run player attains a strictly higher payoff when they have incentives for reputation formation"), at a fixed discount factor as in Supplemental Appendix B.3, applied to the chain-store game of Section 4 (Tables 1-2, p. 18): if ε < ε̄, then for every discount factor d close enough to 1 and every prior p ∈ (0,1), the best complete-information Markov payoff is 2ε/(1-dε), the worst Markov payoff with reputation (commitment action Fight) is exactly (1-η)(2-δ)/(1-d(1-η)), and the former is strictly smaller. -/
theorem chain_store_discounted_reputation_premium (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) :
    ∃ dlow < 1, ∀ d ∈ Set.Ioo dlow 1, ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (game δ ε η).toEnv.upperMarkov (fight δ ε η) d 1 = 2 * ε / (1 - d * ε) ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p =
        (1 - η) * (2 - δ) / (1 - d * (1 - η)) ∧
      2 * ε / (1 - d * ε) < (1 - η) * (2 - δ) / (1 - d * (1 - η)) := by sorry

end ReputationExit
