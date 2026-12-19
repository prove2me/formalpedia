-- Prove2me | Theorems.hex_11.hex_52.Thm_ReputationExit_chain_store_fixed_patience_commitment
-- name    : ReputationExit.chain_store_fixed_patience_commitment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:12:31.944368+00:00
-- url     : https://prove2.me/theorems/11526b9a-3f49-59a4-98c6-8f118f125c6a
-- title:
--   Chain store at a fixed discount factor: when Fight is incentive compatible, every Markov equilibrium yields $PF(d)$
-- statement:
--   At a fixed discount factor, this gives an exact criterion for the chain-store incumbent's Fight posture to be incentive compatible. Whenever it holds, reputation delivers the full commitment payoff in every Markov equilibrium (Luo, *Reputation in the Shadow of Exit*, Definition 2, p. 10, and Theorem 1, pp. 14–17, at a fixed discount factor as in Appendix B.3, p. 42, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at $d\in(0,1]$, and the commitment type always fights. Write
--   $$
--   V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},\qquad PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\qquad D(d)=(2-\eta)+d\Big(1-\frac\eta2\Big)V_0(d),
--   $$
--   and assume $V_0(d)\le PF(d)$, so that Fight is a Stackelberg action with $V_*(d)=PF(d)$.
--
--   **Statement.**
--
--   1. Fight satisfies strict $c^*$ incentive compatibility at discount factor $d$ if and only if
--   $$
--   V_0(d)<d\varepsilon\,PF(d)\qquad\text{and}\qquad D(d)<PF(d).
--   $$
--   2. In that case, for every prior $p\in(0,1)$ on the rational type:
--      1. Markov perfect equilibria exist;
--      2. in every Markov perfect equilibrium, the rational incumbent plays Fight for sure on every history reached with positive probability;
--      3. the lowest Markov equilibrium payoff equals $PF(d)$.
--
--   The first inequality says that against an entrant who enters, fighting once and then being treated as committed beats accommodating forever. The second says the same against an entrant who stays out. Because the incentive constraint is affine in the entry probability, these two extreme replies are the only ones that matter.
--
--   **Formalization Note.** `StrictIC d (fight δ ε η)` is Definition 2 at discount factor $d$, with $V_*$ given by `lowerStackelberg d`. `histProb σ.long σ.short h` is the probability of reaching history $h$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Definition 2, p. 10; Theorem 1, pp. 14-17; Appendix B.3, Theorem 3, p. 42; Section 4, p. 18 (chain-store game, Tables 1-2) and the IC computation, pp. 34-35

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Definition 2 (p. 10) and Theorem 1 (pp. 14-17) at a fixed discount factor (the fixed-δ step of Theorem 3, Appendix B.3, p. 42), applied to the chain-store game of Section 4 (Tables 1-2, p. 18; IC computation pp. 34-35): at d ∈ (0,1] with 2ε/(1-dε) ≤ PF(d), Fight is strictly incentive compatible iff 2ε/(1-dε) < dε PF(d) and (2-η) + d(1-η/2)·2ε/(1-dε) < PF(d); in that case, at every prior p ∈ (0,1), Markov equilibria exist, the rational incumbent fights on every positive-probability history, and the lowest Markov payoff is PF(d). -/
theorem chain_store_fixed_patience_commitment (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hstack : 2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η))) :
    ((game δ ε η).toEnv.StrictIC d (fight δ ε η) ↔
      (2 * ε / (1 - d * ε) < d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
        (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) <
          (1 - η) * (2 - δ) / (1 - d * (1 - η)))) ∧
    ((game δ ε η).toEnv.StrictIC d (fight δ ε η) → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty ∧
      (∀ σ μ, (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) d p σ μ →
        ∀ h, 0 < (game δ ε η).toEnv.histProb σ.long σ.short h →
          σ.long h = PMF.pure (fight δ ε η)) ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p =
        (1 - η) * (2 - δ) / (1 - d * (1 - η))) := by sorry

end ReputationExit
