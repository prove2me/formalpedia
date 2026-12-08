-- Prove2me | Theorems.hex_23.hex_b2.Thm_KeylQIT_Separability_proposition_2_4_5
-- name    : KeylQIT.Separability.proposition_2_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:19:04.827557+00:00
-- url     : https://prove2.me/theorems/23b2863d-57e8-5af9-a42e-b06e858ae072
-- title:
--   Proposition 2.4.5 — every ppt state satisfies the reduction criterion; for $\dim H=2$, $\dim K\in\{2,3\}$ the two criteria are equivalent
-- statement:
--   Let $H$, $K$ be finite dimensional and $\rho$ a state on $H\otimes K$. (1) If $\rho$ is a ppt-state, $(\mathrm{Id}\otimes\Theta)\rho\ge0$, then $\rho$ satisfies the reduction criterion (2.25): $1\otimes\rho_K-\rho\ge0$ and $\rho_H\otimes1-\rho\ge0$, with $\rho_K$, $\rho_H$ the restrictions of $\rho$ to $K$ and $H$. (2) If $\dim H=2$ and $\dim K\in\{2,3\}$, $\rho$ satisfies the reduction criterion if and only if it is a ppt-state. Both clauses are stated, the first in every finite dimension.
--
--   Differences from the source:
--   - encoding: states and functionals in B*(H ⊗ K) on finite dimensional Hilbert spaces H, K → complex matrices indexed by finite types H × K; a state is QAlgorithms.IsDensityMatrix (PSD, trace 1); reason: finite dimension; B*(H ⊗ K) is identified with operators through ρ(A) = tr(ρA), as on p. 22; same instances
--   - reading: 1 ⊗ tr_2(ρ) − ρ ≥ 0, tr_1(ρ) ⊗ 1 − ρ ≥ 0 (2.25) → 1_H ⊗ ρ_K − ρ ≥ 0 and ρ_H ⊗ 1_K − ρ ≥ 0, ρ_K = traceLeft ρ (trace over H), ρ_H = traceRight ρ (trace over K); reason: the page derives (2.25) from the reduction map T*(σ) = (tr σ)1 − σ applied on one factor, which gives exactly these operators; any other assignment of tr_1, tr_2 does not type-check when dim H ≠ dim K (the 2 × 3 case)
--   - encoding: dim H = 2, dim K = 2, 3 → Fintype.card H = 2 and (Fintype.card K = 2 ∨ Fintype.card K = 3); reason: dimension of the index type; same instances
--   - encoding: transposition Θ in an arbitrary but fixed orthonormal basis of K → transposition in the canonical basis of the index type K; reason: positivity of (Id ⊗ Θ)ρ does not depend on the chosen basis
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 2.4.5, p. 23

import Definitions.hex_1e.hex_4c.Def_KeylQIT_Separability_Basic

open scoped Matrix ComplexOrder

namespace KeylQIT.Separability

/-- **Proposition 2.4.5** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Proposition 2.4.5, p. 23). Both clauses, for a state `ρ` on `H ⊗ K`:
(1) in every finite dimension, if `ρ` is a ppt-state then it satisfies the reduction criterion
(2.25); (2) if `dim H = 2` and `dim K ∈ {2, 3}`, `ρ` satisfies the reduction criterion iff it is a
ppt-state. -/
theorem proposition_2_4_5 {H K : Type*} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    (ρ : Matrix (H × K) (H × K) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (IsPPT ρ → SatisfiesReduction ρ) ∧
      (Fintype.card H = 2 → (Fintype.card K = 2 ∨ Fintype.card K = 3) →
        (SatisfiesReduction ρ ↔ IsPPT ρ)) := by sorry

end KeylQIT.Separability
