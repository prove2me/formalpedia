-- Prove2me | Theorems.hex_43.hex_31.Thm_WitnessExpansion_theorem_13
-- name    : WitnessExpansion.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:05.271517+00:00
-- url     : https://prove2.me/theorems/43310764-332b-5928-908c-0e16200ce779
-- title:
--   Theorem 13 — WE 4-norm for qubit magic
-- statement:
--   For every $n$-qubit state $\rho$ and positive semidefinite $O$ ($d=2^n$): $\|\rho\|^4_{O,\mathrm{Cl}_n,4}=\sum_{\lambda\vdash4,\ \ell(\lambda)\le d}d_\lambda\left[\frac{\hat q_\lambda(\rho)\hat q_\lambda(O)}{D^+_\lambda}+\frac{(\hat p_\lambda(\rho)-\hat q_\lambda(\rho))(\hat p_\lambda(O)-\hat q_\lambda(O))}{D^-_\lambda}\right]$ (E19), terms with zero denominator omitted; thus the coefficients of Theorem 6 are $a_\lambda=\hat q_\lambda(O)$, $b_\lambda=\hat p_\lambda(O)-\hat q_\lambda(O)$ (E20).
--
--   Differences from the source:
--   - encoding: n-qubit Hilbert space, d = 2^n → basis Fin n → Fin 2 (published FermiCap.Gaussian.Qubits), qubit 0 the first factor; reason: relabelling of the computational basis
--   - encoding: Haar measure of Cl_n (normalizer of the Pauli group in U(d), containing all global phases) → haarProb (clifford n); reason: the normalizer of a finite set is closed; global phases do not change Tr(U†OUρ)
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: terms with zero denominator are omitted → the same terms written as x / D^±_λ with Lean's x/0 = 0; reason: a term with D^±_λ = 0 contributes 0, which is omitting it
--   - encoding: (C^d)^{⊗4}, P^{(4)}_π, p_λ, q_λ, p̂_λ, q̂_λ, χ_λ, d_λ, D^±_λ → Fin 4 → Qubits n, permOp, pMom, qMom, pHat, qHat (character sums (E16)), chi (Table II), spechtDim, dPlus, dMinus (Table I); reason: the paper's definitions; π is any permutation of cycle type λ
--   - encoding: real-valued identity → stated in ℂ (real quantities cast); reason: the right-hand side is a sum of complex traces that is real; equality in ℂ is the same statement
-- source:
--   arXiv:2606.27105v1, Theorem 13, p. 40

import Mathlib
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian Part4


/-- **Theorem 13** (WE 4-norm for qubit magic), arXiv:2606.27105v1, p. 40. For every `n`-qubit
state `ρ` and positive semidefinite `O` (`d = 2^n`),
`‖ρ‖⁴_{O,Cl_n,4} = Σ_{λ⊢4, ℓ(λ)≤d} d_λ[q̂_λ(ρ)q̂_λ(O)/D^+_λ + (p̂_λ(ρ)−q̂_λ(ρ))(p̂_λ(O)−q̂_λ(O))/D^-_λ]`
(E19), the terms with zero denominator being omitted (`x/0 = 0`); so the coefficients of Theorem 6
are `a_λ = q̂_λ(O)`, `b_λ = p̂_λ(O) − q̂_λ(O)` (E20). -/
theorem theorem_13 (n : ℕ) (O : Op n) (hO : O.PosSemidef) (ρ : Op n) (hρ : IsState ρ) :
    ((weMoment O (clifford n) 4 ρ : ℝ) : ℂ) =
      ∑ lam ∈ (Finset.univ : Finset Part4).filter (fun lam => lam.len ≤ 2 ^ n),
          (spechtDim lam : ℂ) * (qHat lam ρ * qHat lam O / dPlus ((2 : ℂ) ^ n) lam +
            (pHat lam ρ - qHat lam ρ) * (pHat lam O - qHat lam O) / dMinus ((2 : ℂ) ^ n) lam) := by sorry

end WitnessExpansion
