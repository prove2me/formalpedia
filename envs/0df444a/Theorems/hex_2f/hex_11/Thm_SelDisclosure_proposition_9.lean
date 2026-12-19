-- Prove2me | Theorems.hex_2f.hex_11.Thm_SelDisclosure_proposition_9
-- name    : SelDisclosure.proposition_9
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:41.839903+00:00
-- url     : https://prove2.me/theorems/2f112d0e-15dd-5e1c-87cb-71cf5238504e
-- title:
--   Proposition 9 — pairwise more distinguishing experiments raise the receiver's payoff (corrected: positive-mass imitators for strictness)
-- statement:
--   **Proposition 9 (Improvement).** Let the experiments $\mathcal E=(\mathcal D,\{f_j\})$ and $\mathcal E'=(\mathcal D',\{f'_j\})$ be used in otherwise identical main-text games, with imitation equilibrium actions $a$ and $a'$.
--   - If $r'_j(k)\ge r_j(k)$ for all $k>j$, then $\mathbb E_{a,\theta}[u_r(a)]\le\mathbb E_{a',\theta}[u_r(a')]$.
--   - If, in addition, $r'_j(k)>r_j(k)$ for some $j,k$ such that a set of types $\mu f_j$ of positive prior mass imitates datasets $\hat\mu f_k$ (sends, with positive probability, a complete dataset of state $k$ other than its own) under the imitation equilibrium with $\mathcal E$, then $\mathbb E_{a,\theta}[u_r(a)]<\mathbb E_{a',\theta}[u_r(a')]$.
--
--   Differences from the source:
--   - correction: there is some μ f_j imitating μ̂ f_k under the imitation equilibrium with E → the types μ f_j (μ ∈ [0,1]) that imitate state k (send, with positive probability, a complete dataset of state k other than their own dataset) have positive prior mass; reason: a single imitating type has prior mass zero and cannot move the receiver's ex-ante expectation; the proof compares expectations over the type distribution; excluded cases: instances where only a null set of state-j types imitates state k
--   - encoding: the receiver's payoff E_{a,θ}[u_r(a)] with u_r single-peaked at the posterior mean → `eqReceiverPayoff`: ∫ u_r(E_{β(·|m)}[θ], θ) d(q ⊗ σ), with `IsReceiverUtility G ur` (differentiable, strictly single-peaked expected utility); reason: the receiver best-responds with the posterior mean; u_r is a parameter satisfying the standing assumption (pp. 4–5), not only squared loss
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Proposition 9, pp. 20–21 (PDF 21–22)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Proposition 9** (Improvement; Gao, arXiv:2204.07191v3, Proposition 9, pp. 20–21
(PDF 21–22)). Let the experiments `E = (𝒟, {f_j})` and `E' = (𝒟', {f'_j})` be used in otherwise
identical main-text games `G`, `G'`, with imitation equilibrium actions `a`, `a'`.
* If `r'_j(k) ≥ r_j(k)` for all `k > j`, then `E[u_r(a, θ)] ≤ E[u_r(a', θ)]`.
* If, in addition, `r'_j(k) > r_j(k)` for some `j, k` such that types `μ f_j` imitate
  datasets `μ̂ f_k` of state `k` under the imitation equilibrium with `E` (a set of such types
  of positive prior mass; a type imitates when it sends, with positive probability, a complete
  dataset of state `k` other than its own dataset), then `E[u_r(a, θ)] < E[u_r(a', θ)]`.

Correction: the second bullet requires the imitating types to have positive prior mass; the
source's "some `μ f_j`" also admits a single type, which has prior mass zero. -/
theorem proposition_9 {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D'] (G : Game J D)
    (G' : Game J D') (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β') :
    ((∀ j k : Fin J, j < k → distFactor G.f j k ≤ distFactor G'.f j k) →
      eqReceiverPayoff G ur σ β ≤ eqReceiverPayoff G' ur σ' β') ∧
    ((∀ j k : Fin J, j < k → distFactor G.f j k ≤ distFactor G'.f j k) →
      (∃ j k : Fin J, distFactor G.f j k < distFactor G'.f j k ∧
        0 < typeLaw G {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
          σ t {m | ∃ μ' ∈ Set.Icc (0 : ℝ) 1, m = dataset G (μ', k) ∧ m ≠ dataset G t} ≠ 0}) →
      eqReceiverPayoff G ur σ β < eqReceiverPayoff G' ur σ' β') := by sorry

end SelDisclosure
