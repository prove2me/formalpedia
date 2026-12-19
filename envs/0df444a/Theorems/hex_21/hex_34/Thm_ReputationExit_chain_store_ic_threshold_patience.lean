-- Prove2me | Theorems.hex_21.hex_34.Thm_ReputationExit_chain_store_ic_threshold_patience
-- name    : ReputationExit.chain_store_ic_threshold_patience
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:37:13.546596+00:00
-- url     : https://prove2.me/theorems/21349061-75a1-584f-90ef-699c7e1ebfdd
-- title:
--   Chain store: the IC threshold $\bar\varepsilon(d)$ rises with patience, so incentive compatibility of Fight persists as $d$ grows
-- statement:
--   In the chain store, patience makes deterrence easier to sustain. The exit threshold below which Fight is incentive compatible rises with the discount factor, and incentive compatibility, once achieved, survives any increase in patience (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.2, p. 41, patience effect, for the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. For a discount factor $d\in(0,1]$ write
--   $$
--   PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\qquad \bar\varepsilon(d)=\frac1d\Big(1-\frac{2}{d\,PF(d)}\Big),
--   $$
--   and recall the undiscounted threshold $\bar\varepsilon=1-\frac2K$ with $K=\frac{(1-\eta)(2-\delta)}{\eta}$.
--
--   **Statement.**
--
--   1. The map $d\mapsto\bar\varepsilon(d)$ is strictly increasing on $(0,1]$.
--   2. $\bar\varepsilon(1)=\bar\varepsilon$.
--   3. If $0<d\le d'\le1$, $\frac{2\varepsilon}{1-d\varepsilon}\le PF(d)$, and Fight satisfies strict $c^*$ incentive compatibility at $d$, then Fight satisfies strict $c^*$ incentive compatibility at $d'$.
--
--   Item 1 follows from the closed form
--   $$
--   \bar\varepsilon(d)=\frac{(1-\eta)(4-\delta)\,d-2}{(1-\eta)(2-\delta)\,d^2}.
--   $$
--   Item 3 is the chain-store instance of the paper's observation that longer-lived firms care more about deterring entrants. Since $\bar\varepsilon(d)<\bar\varepsilon$ for $d<1$, the undiscounted threshold is the most permissive one.
--
--   **Formalization Note.** `StrictIC d (fight δ ε η)` is Definition 2 at discount factor $d$. The threshold is written inline as a function of $d$. No Stackelberg hypothesis is needed at $d'$: it follows from the threshold.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.2, p. 41 (patience effect discussion); Section 4, p. 18 (chain-store game, threshold epsilon-bar, Tables 1-2); Definition 2, p. 10

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.2, p. 41 (patience effect: "longer-lived firms care more about ensuring entrants are deterred"), for the chain-store game of Section 4 (Tables 1-2, p. 18): the discounted IC threshold ε̄(d) = (1 - 2/(d PF(d)))/d is strictly increasing on (0,1] with ε̄(1) = ε̄, and strict incentive compatibility of Fight at d persists at every more patient d' ∈ [d,1]. -/
theorem chain_store_ic_threshold_patience (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) :
    StrictMonoOn (fun d : ℝ => (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d)
        (Set.Ioc 0 1) ∧
      (1 - 2 / (1 * ((1 - η) * (2 - δ) / (1 - 1 * (1 - η))))) / 1 = epsilonBar δ η ∧
      ∀ d d' : ℝ, 0 < d → d ≤ d' → d' ≤ 1 →
        2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η)) →
        (game δ ε η).toEnv.StrictIC d (fight δ ε η) →
        (game δ ε η).toEnv.StrictIC d' (fight δ ε η) := by sorry

end ReputationExit
