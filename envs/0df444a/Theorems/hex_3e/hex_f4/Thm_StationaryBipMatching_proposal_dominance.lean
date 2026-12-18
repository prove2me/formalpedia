-- Prove2me | Theorems.hex_3e.hex_f4.Thm_StationaryBipMatching_proposal_dominance
-- name    : StationaryBipMatching.proposal_dominance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:46:48.26282+00:00
-- url     : https://prove2.me/theorems/3ef4fbd8-cae8-5a3b-8a26-5242162f6d1f
-- title:
--   Correlated proposals earn at least the independent-chain stationary reward
-- statement:
--   Let $M$ be an instance and let $p_{i,j}\in[0,1]$ be any proposal probabilities. Run the correlated-proposal rule with $p$ (pivotal sampling over the available offline nodes sorted by decreasing reward, match to the first proposer). For each offline type $i$ put
--   $$
--   R_i=\frac{\lambda_i}{\mu_i+\sum_{l}\gamma_l p_{i,l}},
--   $$
--   the stationary mean of the independent Markov chain of type $i$ (birth rate $\lambda_i$, death rate $n(\mu_i+\sum_l\gamma_l p_{i,l})$ in state $n$). Then the gain of the policy satisfies
--   $$
--   \mathrm{Gain}\ \ge\ \sum_j\gamma_j\,\mathbb E_{Q\sim\bigotimes_i\mathrm{Pois}(R_i)}\big[\mathrm{ALG}(j,Q)\big],
--   $$
--   where $\mathrm{ALG}(j,Q)$ is the expected reward of the rule when an online node of type $j$ arrives to queue lengths $Q$.
--
--   This combines the dominance of the true queues over the independent chains (Claim 2.6), their product-Poisson stationary law (Corollary 2.7), monotonicity of $\mathrm{ALG}(j,\cdot)$ and PASTA; it applies to Algorithm 1 ($p=p^{\mathrm{on}}$) and Algorithm 3 ($p=p^{\mathrm{off}}$).
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, arXiv:2411.08218v1, Lemma 2.4, Claim 2.6, Corollary 2.7 (pp. 6-7), Appendix E.2 (p. 44) for Algorithm 3.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Correlated proposals with any proposal probabilities `p ∈ [0,1]` earn at least the stationary
reward of the independent Markov chains: the gain of the policy is at least
`Σ_j γ_j E_{Q∼⊗Pois(R_i)}[ALG(j,Q)]` with `R_i = λ_i/(μ_i + Σ_l γ_l p_{i,l})`. -/
theorem proposal_dominance {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) :
    let R := fun i => (M.offRate i / (M.patience i + ∑ l, M.onRate l * p i l)).toNNReal
    (∑ j, ENNReal.ofReal (M.onRate j) * ∑' q : Fin m → ℕ,
      ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {q i}) * M.proposalGain p j q).toEReal ≤
      M.gain (rulePolicy M (M.proposalRule p)) := by sorry

end StationaryBipMatching
