-- Prove2me | Theorems.hex_13.hex_65.Thm_DIQKDCollective_step_3_eq_6
-- name    : DIQKDCollective.step_3_eq_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:51.562815+00:00
-- url     : https://prove2.me/theorems/1365b64e-2670-5fdf-8581-49b5a18c76fb
-- title:
--   Proof, Step 3, Eq. (6) — $\chi_\lambda(B_1:E)\le F(S_\lambda)$ for Bell-diagonal states and $(x,z)$-plane $B_1$
-- statement:
--   Let $\rho_\lambda$ be a Bell-diagonal state whose weights $\lambda$ are ordered as in (5). Let Eve hold its purification $|\psi_\lambda\rangle$, and let $B_1=\cos\varphi\,\sigma_z+\sin\varphi\,\sigma_x$ be a measurement in the $(x,z)$ plane. Then
--   $$\chi_\lambda(B_1:E)\le F(S_\lambda)=h\Big(\frac{1+\sqrt{(S_\lambda/2)^2-1}}{2}\Big),\qquad S_\lambda=2\sqrt2\sqrt{(\lambda_{\Phi^+}-\lambda_{\Psi^-})^2+(\lambda_{\Phi^-}-\lambda_{\Psi^+})^2},$$
--   with $\chi_\lambda$ the symmetrized Holevo quantity and $F(s)=1$ for $s\le2$.
--
--   Differences from the source:
--   - generalization: F(s) = h((1 + √((s/2)² − 1))/2) only for s ≥ 2 (the root is undefined below 2) → F extended by Real.sqrt, so F(s) = 1 for |s| ≤ 2; reason: S_λ can be below 2, where the printed F is undefined; there F = 1 ≥ χ. Where S_λ ≥ 2 it is the printed statement
--   - reading: χ_λ(B1 : E); "S_λ … is the largest violation of the CHSH inequality by ρ_λ" → the symmetrized Holevo quantity of |ψ_λ⟩; S_λ is the displayed formula only; reason: for a Bell-diagonal state Bob's marginal is uniform, so the two χ agree; the maximal-violation property is quoted from [18, 20] and is not this paper's result
--   - encoding: Eve holds a purification of ρ_λ → |ψ_λ⟩ = Σ_k √λ_k |Bell_k⟩|k⟩; reason: the Holevo quantity does not depend on the purification chosen
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Proof, Step 3, Eq. (6) (p. 3)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Proof, Step 3, Eq. (6)** (p. 3). For a Bell-diagonal state `ρ_λ` with ordered weights,
Eve holding `|ψ_λ⟩`, and `B₁ = cos φ σz + sin φ σx` in the `(x, z)` plane,
`χ_λ(B₁ : E) ≤ F(S_λ) = h((1 + √((S_λ/2)² − 1))/2)`. -/
theorem step_3_eq_6 (lam : Fin 4 → ℝ) (hlam : IsProb4 lam) (hord : IsOrdered lam) (φ : ℝ) :
    chiSym (proj (purifBell lam)) (ofObs (xzObs φ)) ≤ Fbound (Slam lam) := by sorry

end DIQKDCollective
