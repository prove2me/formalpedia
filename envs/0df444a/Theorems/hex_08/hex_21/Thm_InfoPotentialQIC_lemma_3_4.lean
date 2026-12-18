-- Prove2me | Theorems.hex_08.hex_21.Thm_InfoPotentialQIC_lemma_3_4
-- name    : InfoPotentialQIC.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:25.350488+00:00
-- url     : https://prove2.me/theorems/0821f819-4d49-56d5-a48f-0ed6767cb0e7
-- title:
--   Lemma 3.4 — the potential is invariant under isometries on $K$
-- statement:
--   Let $\alpha_T$ be a positive definite density operator, $\rho$ a state on $T\otimes K$, $U_K:K\to K'$ an isometry and $U=I_T\otimes U_K$. Then $V(U\rho U^\dagger,T,K')=V(\rho,T,K)$.
--
--   Differences from the source: none.
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 3.4, p. 12

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 3.4, p. 12. The potential does not change under
isometries on register `K`: for an isometry `U_K : K → K′`, `U = I_T ⊗ U_K` and `ρ̃ = U ρ U†`,
`V(ρ̃, T, K′) = V(ρ, T, K)`. -/
theorem lemma_3_4 {T K K' : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] (α : Matrix T T ℂ) (hα : IsPosDefDensity α)
    (UK : Matrix K' K ℂ) (hU : IsIsometry UK) (ρ : Matrix (T × K) (T × K) ℂ) (hρ : IsDensity ρ) :
    infoPotential α (((1 : Matrix T T ℂ) ⊗ₖ UK) * ρ * ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ) =
      infoPotential α ρ := by sorry

end InfoPotentialQIC
