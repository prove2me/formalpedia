-- Prove2me | Theorems.hex_00.hex_75.Thm_ReputationExit_chain_store_discounted_separation
-- name    : ReputationExit.chain_store_discounted_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:42:06.775533+00:00
-- url     : https://prove2.me/theorems/007502ee-4693-513f-80f3-183dae3ee281
-- title:
--   Discounted chain store without enforcement: no pooling on Fight, and pure starts pay $V_0(d)$ or $D(d)$
-- statement:
--   At a discount factor at which Fight is not enforceable even against staying out, the rational chain-store incumbent never pools on Fight at the start of a Markov equilibrium. A pure start is Accommodate, and its payoff depends only on whether the commitment type is more or less likely than not (Luo, *Reputation in the Shadow of Exit*, proof of Theorem 1 (converse), pp. 33–34, discounted form of Appendix B.3, p. 42, in the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at $d\in(0,1]$, and the commitment type always fights. Write
--   $$
--   V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},\qquad PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\qquad D(d)=(2-\eta)+d\Big(1-\frac\eta2\Big)V_0(d).
--   $$
--   Let $(\sigma,\mu)$ be a Markov perfect equilibrium at prior $p\in(0,1)$ on the rational type. Write $\sigma_L(\varnothing)$ for the rational type's first-period mixed action and $U$ for its equilibrium payoff.
--
--   **Statement.** Suppose $PF(d)<D(d)$. Then:
--
--   1. $\sigma_L(\varnothing)(\text{Accommodate})>0$;
--   2. if $\sigma_L(\varnothing)$ is pure, then $\sigma_L(\varnothing)$ is Accommodate for sure, and
--   $$
--   U=\begin{cases} V_0(d), & p>\tfrac12,\\[2pt] D(d), & p<\tfrac12.\end{cases}
--   $$
--
--   When the rational type is likely ($p>\frac12$), the first entrant enters, and the separated incumbent earns only the static value. When the commitment type is likely ($p<\frac12$), the first entrant stays out, and the rational type cashes in one period of deterrence before being revealed.
--
--   **Formalization Note.** `σ.long [] (game δ ε η).toEnv.zero` is the first-period probability of action $0$ (Accommodate), and `eqPayoff d σ` is the rational type's discounted equilibrium payoff.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (converse), p. 15, and its proof, pp. 33-34; Appendix B.3, Theorem 3, p. 42; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), cases where c* is not enforceable against its own best reply, pp. 33-34, in the discounted form of Appendix B.3 (p. 42), applied to the chain-store game of Section 4 (Tables 1-2, p. 18) at a fixed discount factor d ∈ (0,1] with PF(d) < D(d): every Markov equilibrium accommodates with positive probability in the first period; a pure first-period action is Accommodate, and it yields 2ε/(1-dε) if p > 1/2 and (2-η) + d(1-η/2)·2ε/(1-dε) if p < 1/2. -/
theorem chain_store_discounted_separation (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hfail : (1 - η) * (2 - δ) / (1 - d * (1 - η)) <
      (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : (game δ ε η).toEnv.Strategy)
    (μ : (game δ ε η).toEnv.History → ℝ)
    (hm : (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) d p σ μ) :
    σ.long [] (game δ ε η).toEnv.zero ≠ 0 ∧
      ((∃ c, σ.long [] = PMF.pure c) →
        σ.long [] = PMF.pure (game δ ε η).toEnv.zero ∧
        (1 / 2 < p → (game δ ε η).toEnv.eqPayoff d σ = 2 * ε / (1 - d * ε)) ∧
        (p < 1 / 2 → (game δ ε η).toEnv.eqPayoff d σ =
          (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)))) := by sorry

end ReputationExit
