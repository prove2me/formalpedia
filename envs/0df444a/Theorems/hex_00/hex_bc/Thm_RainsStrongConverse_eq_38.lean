-- Prove2me | Theorems.hex_00.hex_bc.Thm_RainsStrongConverse_eq_38
-- name    : RainsStrongConverse.eq_38
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:05.515478+00:00
-- url     : https://prove2.me/theorems/00bc9a6e-dafb-519f-8426-2675cad70523
-- title:
--   Eq. (38) — subadditivity of the Rényi Rains relative entropy on tensor products
-- statement:
--   For all bipartite states $\rho_{AB}$, $\sigma_{A'B'}$ and every $\alpha\in(0,1)\cup(1,\infty)$,
--   $$\widetilde R_\alpha(AA'{:}BB')_{\rho\otimes\sigma}\ \le\ \widetilde R_\alpha(A{:}B)_\rho+\widetilde R_\alpha(A'{:}B')_\sigma,$$
--   where $\rho\otimes\sigma$ is regarded as a state of the bipartition $AA'{:}BB'$.
--
--   Differences from the source:
--   - encoding: ρ ⊗ σ as a state of AA′ : BB′ → the Kronecker product on (A×B)×(A′×B′) reindexed by the factor permutation to (A×A′)×(B×B′); reason: Lean convention for regrouping tensor factors; same instances
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: (1/(α−1)) log Q̃α(ρ‖τ) for α ∈ (0,1) when Q̃α(ρ‖τ) = 0 (log 0 undefined) → +∞; reason: the limiting value of the formula; it only fills a case the paper leaves undefined and no infimum over PPT′ attains it; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Eq. (38) (Section III-C, p. 5), p. 5

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Eq. (38) (Section III-C, p. 5): the Rényi Rains relative entropy is
subadditive, `R̃_α(AA′:BB′)_{ρ⊗σ} ≤ R̃_α(A:B)_ρ + R̃_α(A′:B′)_σ` for all bipartite states
`ρ_{AB}`, `σ_{A′B′}` and `α ∈ (0,1) ∪ (1,∞)` (`ρ ⊗ σ` regrouped as a state of `AA′ : BB′`). -/
theorem eq_38 {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] (α : ℝ)
    (hα : (0 < α ∧ α < 1) ∨ 1 < α) (ρ : Matrix (a × b) (a × b) ℂ)
    (σ : Matrix (a' × b') (a' × b') ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    renyiRains α (Matrix.reindex (Equiv.prodProdProdComm a b a' b')
        (Equiv.prodProdProdComm a b a' b') (ρ ⊗ₖ σ)) ≤
      renyiRains α ρ + renyiRains α σ := by sorry

end RainsStrongConverse
