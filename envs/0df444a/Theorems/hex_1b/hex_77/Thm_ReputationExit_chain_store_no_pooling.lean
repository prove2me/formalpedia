-- Prove2me | Theorems.hex_1b.hex_77.Thm_ReputationExit_chain_store_no_pooling
-- name    : ReputationExit.chain_store_no_pooling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:07:41.832722+00:00
-- url     : https://prove2.me/theorems/1b7782ab-cab3-59ba-bde0-d14d49bd5692
-- title:
--   Chain store, $1-\frac{2-\eta}K<\varepsilon<1$: Markov equilibria never pool on Fight; a pure start means accommodating for $\frac{2\varepsilon}{1-\varepsilon}$
-- statement:
--   When exit after entry is mild, reputation cannot make the undiscounted chain-store incumbent pool on Fight. If it does not mix at the start, it accommodates and earns exactly the static payoff (Luo, *Reputation in the Shadow of Exit*, proof of Theorem 1 (converse), pp. 31–34, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. Here $K=\frac{(1-\eta)(2-\delta)}{\eta}$. There is no discounting, and the commitment type always fights. Let $(\sigma,\mu)$ be a Markov perfect equilibrium for prior $p\in(0,1)$ on the rational type, and write $\sigma_L(\varnothing)$ for the rational type's first-period mixed action.
--
--   **Statement.** Suppose $1-\frac{2-\eta}{K}<\varepsilon<1$. Then:
--
--   1. $\sigma_L(\varnothing)(\text{Accommodate})>0$;
--   2. if $\sigma_L(\varnothing)$ is a pure action and $p>\frac12$, then $\sigma_L(\varnothing)$ is Accommodate for sure, and the rational incumbent's equilibrium payoff equals
--   $$
--   \frac{2\varepsilon}{1-\varepsilon},
--   $$
--   the value of accommodating forever.
--
--   The condition says that fighting forever is worth less than a one-period deviation to Accommodate followed by the static payoff, even when entrants stay out: $K<\frac{2-\eta}{1-\varepsilon}$. Fight is then not enforceable, the rational type separates from the committed type, and reputation confers no benefit in a pure-strategy start.
--
--   **Formalization Note.** `σ.long [] (game δ ε η).toEnv.zero` is the first-period probability of the action $0$ (Accommodate). `eqPayoff 1 σ` is the rational type's undiscounted equilibrium payoff in the platform model.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (converse), p. 15, and its proof, pp. 31-34 (cases where c* is not enforceable); Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), pp. 31-34 (the case where c* is not enforceable even against its own best reply), applied to the undiscounted chain-store game of Section 4 (Tables 1-2, p. 18): if 1 - (2-η)/K < ε < 1, then in every Markov equilibrium with commitment action Fight and prior p ∈ (0,1) the rational incumbent accommodates with positive probability in the first period; and if its first-period action is pure and p > 1/2, it accommodates for sure and earns exactly the static payoff 2ε/(1-ε). -/
theorem chain_store_no_pooling (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hfail : 1 - (2 - η) / K δ η < ε)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : (game δ ε η).toEnv.Strategy)
    (μ : (game δ ε η).toEnv.History → ℝ)
    (hm : (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) 1 p σ μ) :
    σ.long [] (game δ ε η).toEnv.zero ≠ 0 ∧
      ((∃ c, σ.long [] = PMF.pure c) → 1 / 2 < p →
        σ.long [] = PMF.pure (game δ ε η).toEnv.zero ∧
          (game δ ε η).toEnv.eqPayoff 1 σ = 2 * ε / (1 - ε)) := by sorry

end ReputationExit
