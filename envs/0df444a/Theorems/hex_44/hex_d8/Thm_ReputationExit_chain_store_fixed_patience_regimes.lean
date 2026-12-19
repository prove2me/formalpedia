-- Prove2me | Theorems.hex_44.hex_d8.Thm_ReputationExit_chain_store_fixed_patience_regimes
-- name    : ReputationExit.chain_store_fixed_patience_regimes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:41:25.821386+00:00
-- url     : https://prove2.me/theorems/44d8badf-f0f3-565c-bee2-d809b3a405ae
-- title:
--   Chain store at a fixed discount factor: three reputation regimes separated by $\bar\varepsilon(d)<\hat\varepsilon(d)$
-- statement:
--   At a fixed discount factor, the chain-store incumbent's Markov reputation payoffs fall into three regimes, separated by two explicit thresholds on the post-entry survival probability $\varepsilon$ (Luo, *Reputation in the Shadow of Exit*, Theorem 1 and its converse, pp. 14–17 and 31–34, at a fixed discount factor as in Appendix B.3, p. 42, in the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at $d\in(0,1]$, and the commitment type always fights. Write
--   $$
--   PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\qquad V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},
--   $$
--   and assume $V_0(d)<PF(d)$. Define
--   $$
--   \bar\varepsilon(d)=\frac1d\Big(1-\frac{2}{d\,PF(d)}\Big),\qquad \hat\varepsilon(d)=\frac1d\Big(1-\frac{2-\eta}{PF(d)}\Big).
--   $$
--   For a prior $p$ on the rational type, $\mathcal M_d(p)$ is the set of Markov equilibrium payoffs of the rational type, and $\underline U^M_d(p)=\inf\mathcal M_d(p)$.
--
--   **Statement.**
--
--   0. $\bar\varepsilon(d)<\hat\varepsilon(d)$.
--   1. If $\varepsilon<\bar\varepsilon(d)$, then $\underline U^M_d(p)=PF(d)$ for every $p\in(0,1)$.
--   2. If $\bar\varepsilon(d)<\varepsilon\le\hat\varepsilon(d)$, there is $e>0$ such that, for all $p<1$ close enough to $1$, $\mathcal M_d(p)\ne\varnothing$ and $\underline U^M_d(p)\le PF(d)-e$.
--   3. If $\varepsilon>\hat\varepsilon(d)$, then for every $p\in(0,1)$, every element of $\mathcal M_d(p)$ lies in the closed interval with endpoints $V_0(d)$ and $\frac{2-\eta}{1-d\varepsilon}$.
--
--   In regime 1 reputation secures the commitment payoff. In regime 2 Fight survives against entrants who stay out but not against entry, so separating equilibria keep the payoff uniformly lower. In regime 3 Fight is not even enforceable against staying out, and reputation buys at most one period of deterrence. At $d=1$, $\bar\varepsilon(1)=1-\frac2K$ and $\hat\varepsilon(1)=1-\frac{2-\eta}K$, which are the thresholds of the undiscounted analysis.
--
--   **Formalization Note.** `uIcc a b` is the closed interval between $a$ and $b$ in either order. The filter `𝓝[<] 1` expresses "for all $p<1$ close enough to $1$".
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1, pp. 14-17, and its converse proof, pp. 31-34; Appendix B.3, p. 42; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore Filter Topology

/-- Luo, arXiv:2404.18884v8, Theorem 1 and its converse (pp. 14-17, 31-34) at a fixed discount factor (Appendix B.3, p. 42), in the chain-store game of Section 4 (Tables 1-2, p. 18): with PF(d) > 2ε/(1-dε) and the thresholds ε̄(d) = (1 - 2/(d PF))/d < ε̂(d) = (1 - (2-η)/PF)/d, (i) ε < ε̄(d) gives lowest Markov payoff PF(d) at every prior; (ii) ε̄(d) < ε ≤ ε̂(d) gives a uniform loss below PF(d) for priors near 1; (iii) ε > ε̂(d) confines every Markov payoff between 2ε/(1-dε) and (2-η)/(1-dε). -/
theorem chain_store_fixed_patience_regimes (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hgap : 2 * ε / (1 - d * ε) < (1 - η) * (2 - δ) / (1 - d * (1 - η))) :
    (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d <
        (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d ∧
    (ε < (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p =
        (1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
    ((1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d < ε →
      ε ≤ (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d →
      ∃ e > 0, ∀ᶠ p in 𝓝[<] (1 : ℝ),
        ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty ∧
        (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p ≤
          (1 - η) * (2 - δ) / (1 - d * (1 - η)) - e) ∧
    ((1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d < ε →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p ⊆
        Set.uIcc (2 * ε / (1 - d * ε)) ((2 - η) / (1 - d * ε))) := by sorry

end ReputationExit
