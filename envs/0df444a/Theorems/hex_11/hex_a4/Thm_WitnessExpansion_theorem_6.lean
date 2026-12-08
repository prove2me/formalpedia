-- Prove2me | Theorems.hex_11.hex_a4.Thm_WitnessExpansion_theorem_6
-- name    : WitnessExpansion.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:52:56.075483+00:00
-- url     : https://prove2.me/theorems/11a43308-d15d-5e03-b1e7-fbe5b8d53827
-- title:
--   Theorem 6 — WE 4-norm for qubit magic (coefficients from (E20))
-- statement:
--   For every $n$-qubit state $\rho$ and positive semidefinite $O$ ($d=2^n$): $\|\rho\|^4_{O,\mathrm{Cl}_n,4}=\sum_{\lambda\vdash4,\ \ell(\lambda)\le d}d_\lambda\left[\frac{\hat q_\lambda(\rho)a_\lambda}{D^+_\lambda}+\frac{(\hat p_\lambda(\rho)-\hat q_\lambda(\rho))b_\lambda}{D^-_\lambda}\right]$ (58), terms with zero denominator omitted, with constants $a_\lambda=\hat q_\lambda(O)$, $b_\lambda=\hat p_\lambda(O)-\hat q_\lambda(O)$ determined by $O$; $\hat q_\lambda(\rho)$ are linear combinations of the Pauli moments $q_\mu(\rho)=\mathrm{Tr}(P^{(4)}_\pi Q\rho^{\otimes4})$ (60) and $\hat p_\lambda(\rho)$ the linear combinations (E17) of $1,r_2,r_2^2,r_3,r_4$, $r_k=\mathrm{Tr}\rho^k$ (59).
--
--   Differences from the source:
--   - reading: ‘constants a_λ, b_λ are determined by the operator O’ → a_λ = q̂_λ(O), b_λ = p̂_λ(O) − q̂_λ(O); reason: the paper identifies them in (E20); an unspecified ‘determined by O’ would be contentless
--   - reading: p̂_λ(ρ) ‘linear combinations of the state moments 1, r_2, r_2², r_3, r_4’ → the explicit combinations (E17); reason: (E17) is the paper's explicit form of these combinations
--   - encoding: n-qubit Hilbert space, d = 2^n → basis Fin n → Fin 2 (published FermiCap.Gaussian.Qubits), qubit 0 the first factor; reason: relabelling of the computational basis
--   - encoding: Haar measure of Cl_n (normalizer of the Pauli group in U(d), containing all global phases) → haarProb (clifford n); reason: the normalizer of a finite set is closed; global phases do not change Tr(U†OUρ)
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: terms with zero denominator are omitted → the same terms written as x / D^±_λ with Lean's x/0 = 0; reason: a term with D^±_λ = 0 contributes 0, which is omitting it
--   - encoding: (C^d)^{⊗4}, P^{(4)}_π, p_λ, q_λ, p̂_λ, q̂_λ, χ_λ, d_λ, D^±_λ → Fin 4 → Qubits n, permOp, pMom, qMom, pHat, qHat (character sums (E16)), chi (Table II), spechtDim, dPlus, dMinus (Table I); reason: the paper's definitions; π is any permutation of cycle type λ
--   - encoding: real-valued identity → stated in ℂ (real quantities cast); reason: the right-hand side is a sum of complex traces that is real; equality in ℂ is the same statement
-- source:
--   arXiv:2606.27105v1, Theorem 6, p. 10

import Mathlib
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian Part4


/-- **Theorem 6** (WE 4-norm for qubit magic), arXiv:2606.27105v1, p. 10. For every `n`-qubit state
`ρ` and positive semidefinite `O` (`d = 2^n`),
`‖ρ‖⁴_{O,Cl_n,4} = Σ_{λ⊢4, ℓ(λ)≤d} d_λ[q̂_λ(ρ)a_λ/D^+_λ + (p̂_λ(ρ)−q̂_λ(ρ))b_λ/D^-_λ]` (58), terms
with zero denominator omitted (`x/0 = 0`), with the constants `a_λ = q̂_λ(O)`,
`b_λ = p̂_λ(O) − q̂_λ(O)` determined by `O` (identified in (E20)); `q̂_λ(ρ)` are the linear
combinations (E16) of the Pauli moments `q_μ(ρ) = Tr(P^{(4)}_π Qρ^{⊗4})` (60), and `p̂_λ(ρ)` are the
linear combinations (E17) of the state moments `1, r_2, r_2², r_3, r_4`, `r_k = Tr(ρ^k)` (59). -/
theorem theorem_6 (n : ℕ) (O : Op n) (hO : O.PosSemidef) (ρ : Op n) (hρ : IsState ρ) :
    let a : Part4 → ℂ := fun lam => qHat lam O
    let b : Part4 → ℂ := fun lam => pHat lam O - qHat lam O
    let r2 : ℂ := (ρ ^ 2).trace
    let r3 : ℂ := (ρ ^ 3).trace
    let r4 : ℂ := (ρ ^ 4).trace
    ((weMoment O (clifford n) 4 ρ : ℝ) : ℂ) =
      ∑ lam ∈ (Finset.univ : Finset Part4).filter (fun lam => lam.len ≤ 2 ^ n),
          (spechtDim lam : ℂ) * (qHat lam ρ * a lam / dPlus ((2 : ℂ) ^ n) lam +
            (pHat lam ρ - qHat lam ρ) * b lam / dMinus ((2 : ℂ) ^ n) lam) ∧
    pHat p4 ρ = (1 + 6 * r2 + 3 * r2 ^ 2 + 8 * r3 + 6 * r4) / 24 ∧
    pHat p31 ρ = (1 + 2 * r2 - r2 ^ 2 - 2 * r4) / 8 ∧
    pHat p22 ρ = (1 + 3 * r2 ^ 2 - 4 * r3) / 12 ∧
    pHat p211 ρ = (1 - 2 * r2 - r2 ^ 2 + 2 * r4) / 8 ∧
    pHat p1111 ρ = (1 - 6 * r2 + 3 * r2 ^ 2 + 8 * r3 - 6 * r4) / 24 := by sorry

end WitnessExpansion
