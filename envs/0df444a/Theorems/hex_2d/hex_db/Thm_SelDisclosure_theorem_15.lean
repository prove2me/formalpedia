-- Prove2me | Theorems.hex_2d.hex_db.Thm_SelDisclosure_theorem_15
-- name    : SelDisclosure.theorem_15
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:53.801611+00:00
-- url     : https://prove2.me/theorems/2ddb4e5d-dbc3-5f0d-8461-6253283312f6
-- title:
--   Theorem 15 — existence and uniqueness of the imitation equilibrium outcome with state-contingent data mass (corrected: support clause for imitators)
-- statement:
--   **Theorem 15.** Suppose that $g_1,\dots,g_J$, the densities of $\mu$ under the states $\theta_1,\dots,\theta_J$, are continuous on $\mathbb R$ and supported on $[0,1]$. Then there exists a unique imitation equilibrium outcome: an imitation equilibrium exists, any two imitation equilibria have the same outcome $\hat u_j(\mu)$ for all $\mu\in[0,1]$ and all $j$, and some imitation equilibrium, implemented by the burden of proof $\hat\mu_k(u)=\min\{\mu:\hat u_k(\mu)\ge u\}$, satisfies
--   1. $\hat u_j(\mu)$ is continuous and weakly increasing in $\mu\in[0,1]$ for all $j$;
--   2. every type $\mu f_j$ with $\theta_j<\hat u_j(\mu)$ sends, with probability one, a message $\mu'f_k$ with $\mu'=\hat\mu_k(\hat u_k(\mu/r_j(k)))$ and $\theta_k\in A_j(\mu)$.
--
--   Differences from the source:
--   - correction: Theorem 3/15 part 2: σ*(μ f_j) is supported on {μ' f_k : μ' = μ̂_k(û_k(μ/r_j(k))), θ_k ∈ A_j(μ)} for every type μ f_j → the support property for every masquerading type (θ_j < û_j(μ)); types with û_j(μ) ≤ θ_j report μ f_j with probability one by Definition 2.1(b), built into `IsImitationEq`; reason: as printed the clause is false for truthful types: A_J(μ) = ∅ (no k > J), and no probability measure is supported on ∅; Definition 2.1(b) (PDF 8) and Appendix A (PDF 30: σ(μ̂_k(u) f_k | μ̂_k(u) f_k) = 1) show the clause describes imitators; excluded cases: none (truthful types are covered by Definition 2.1(b))
--   - reading: burden of proof μ̂ : [0, θ_J] → ℝ^J → μ̂_k(u) ∈ ℝ ∪ {+∞} (`WithTop ℝ`) for every real u, +∞ when no μ ∈ [0,1] has û_k(μ) ≥ u; reason: the printed domain presumes θ_1 ≥ 0 (Appendix A even says û_k has range [0, θ_k]); Appendix A uses μ̂_k(v) = ∞ when θ_k ≤ v; only values at payoffs in [θ_1, θ_J] occur in the statement
--   - encoding: outcome u_σ(t) = payoff of the best feasible message (max) → `outcomeAt`: supremum of E_{β(·|m)}[θ] over feasible m; reason: equal whenever the maximum exists, which sender optimality guarantees for every type
--   - encoding: a unique imitation equilibrium outcome → any two imitation equilibria have equal û_j(μ) for all μ ∈ [0,1] and all j; reason: the outcome is the map from types (μ, j) to payoffs
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 15, p. 28 (PDF 29)

import Mathlib
import Definitions.hex_d6.hex_21.Def_SelDisclosure_GeneralData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

/-- **Theorem 15** (Gao, *Inference from Selectively Disclosed Data*, arXiv:2204.07191v3,
Theorem 15, p. 28 (PDF 29)). If the state-contingent data-mass densities `g_1, …, g_J` are
continuous on `ℝ` (and supported on `[0,1]`), then an imitation equilibrium exists, and one
exists whose outcome `û` and burden of proof `μ̂_k(u) = min{μ : û_k(μ) ≥ u}` satisfy
1. every `û_j` is continuous and weakly increasing on `[0,1]`;
2. every type `μ f_j` that masquerades (`θ_j < û_j(μ)`) sends, with probability one, a message
   `μ' f_k` with `μ' = μ̂_k(û_k(μ / r_j(k)))` and `θ_k ∈ A_j(μ)`;
and all imitation equilibria have the same outcome `û_j(μ)`, `μ ∈ [0,1]`, `j = 1, …, J`.

Formalization note: clause 2 is stated for the masquerading types; the source states it for
every type, which is false for a type reporting its full dataset (for `j = J`, `A_J(μ) = ∅`),
and Definition 2.1(b), built into `IsImitationEq`, already fixes those types' play. -/
theorem theorem_15 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : GeneralData G) :
    (∃ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ),
      IsImitationEq G σ β ∧
      (∀ j : Fin J, ContinuousOn (uhat G β j) (Set.Icc 0 1) ∧
        MonotoneOn (uhat G β j) (Set.Icc 0 1)) ∧
      ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, G.θ j < uhat G β j μ →
        σ (μ, j) {m | ∃ k ∈ targets G β j μ, ∃ μ' : ℝ,
          burden G β k (uhat G β k (imitMass G j k μ)) = (μ' : WithTop ℝ) ∧
          m = dataset G (μ', k)}ᶜ = 0) ∧
    ∀ (σ₁ : Kernel (ℝ × Fin J) (D → ℝ)) (β₁ : (D → ℝ) → Fin J → ℝ)
      (σ₂ : Kernel (ℝ × Fin J) (D → ℝ)) (β₂ : (D → ℝ) → Fin J → ℝ),
      IsImitationEq G σ₁ β₁ → IsImitationEq G σ₂ β₂ →
        ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, uhat G β₁ j μ = uhat G β₂ j μ := by sorry

end SelDisclosure
