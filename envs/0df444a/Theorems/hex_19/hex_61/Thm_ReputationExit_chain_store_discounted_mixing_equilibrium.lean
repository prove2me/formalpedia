-- Prove2me | Theorems.hex_19.hex_61.Thm_ReputationExit_chain_store_discounted_mixing_equilibrium
-- name    : ReputationExit.chain_store_discounted_mixing_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:55:16.228089+00:00
-- url     : https://prove2.me/theorems/196100ef-81a0-546e-9e89-3d4b6183e8dc
-- title:
--   Discounted chain store, $\bar\varepsilon<\varepsilon<\min(\varepsilon_s,1-\frac{2-\eta}K)$: mixing Markov equilibria pay strictly less than $V_*(d)$
-- statement:
--   When Fight fails incentive compatibility against entry but not against staying out, the discounted chain-store game has Markov equilibria in which the incumbent mixes and earns strictly less than the Stackelberg payoff, however likely rationality is (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.3, Theorem 3 (converse), p. 42, via the mixing case of the proof of Theorem 1 (converse), pp. 32–33; chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad\varepsilon_s=\frac{K}{K+2},\qquad\bar\varepsilon=1-\frac2K .
--   $$
--
--   The incumbent discounts by $d$. The commitment type always fights, and the rational type has prior probability $p$. Let
--
--   $$
--   V_*(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)}
--   $$
--
--   be the value of fighting forever.
--
--   **Statement.** Suppose $\bar\varepsilon<\varepsilon<\varepsilon_s$ and $\varepsilon<1-\frac{2-\eta}{K}$. Then for discount factors $d<1$ arbitrarily close to $1$ (frequently as $d\to1^-$) there is $p_0<1$ such that for every $p\in(p_0,1)$ some Markov equilibrium payoff $v$ of the rational incumbent satisfies
--
--   $$
--   v<V_*(d).
--   $$
--
--   Because $\varepsilon>\bar\varepsilon$, Fight is not incentive compatible against entry. Because $\varepsilon<1-\frac{2-\eta}K$, it is strictly incentive compatible against staying out. At the mixed entry rate where the incumbent is indifferent, the paper's mixing construction yields a Markov equilibrium in which the incumbent mixes in the first period. Its payoff falls short of $V_*(d)$ by $x\,V_*(d)(1-d\varepsilon)>0$, where $x>0$ is the entry probability. So the Stackelberg payoff is not selected.
--
--   **Formalization Note.** `markovPayoffs (fight δ ε η) d p` is the set of Markov equilibrium payoffs of the rational type at discount factor $d$ and prior $p$. The conclusion holds frequently in `𝓝[<] 1`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.3, Theorem 3 (converse), p. 42, with the mixing case of the proof of Theorem 1 (converse), pp. 32-33; Section 4, Proposition 4 (2), p. 18 (Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore Filter Topology

/-- Luo, arXiv:2404.18884v8, Theorem 3 (converse), p. 42, mixing case (second case of the proof of Theorem 1 (converse), pp. 32-33), applied to the chain-store game of Section 4 (Tables 1-2, p. 18): if ε̄ < ε < ε_s and ε < 1 - (2-η)/K, then for discount factors d arbitrarily close to 1 there is p0 < 1 such that for every prior p ∈ (p0, 1) some Markov equilibrium (with commitment action Fight) gives the rational incumbent strictly less than the Stackelberg payoff V_*(d) = (1-η)(2-δ)/(1-d(1-η)). -/
theorem chain_store_discounted_mixing_equilibrium (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : epsilonBar δ η < ε) (hεs : ε < epsilonS δ η)
    (hout : ε < 1 - (2 - η) / K δ η) :
    ∃ᶠ d in 𝓝[<] (1 : ℝ), ∃ p0 < 1, ∀ p ∈ Set.Ioo p0 1,
      ∃ v ∈ (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p,
        v < (1 - η) * (2 - δ) / (1 - d * (1 - η)) := by sorry

end ReputationExit
