-- Prove2me | Theorems.hex_37.hex_29.Thm_WitnessExpansion_corollary_2
-- name    : WitnessExpansion.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:34.837182+00:00
-- url     : https://prove2.me/theorems/3729d4ca-d9b1-5732-b5a5-2ea7ee7a7a64
-- title:
--   Corollary 2 — pure-state reduction of the WE 4-criterion with the triangle witness
-- statement:
--   For $n\ge1$, $d=2^n$ and a pure state $\psi$: $P_2(\psi)=d\,\mathrm{Tr}(Q\psi^{\otimes4})=\frac1d\sum_{P\in\mathcal P_n}|\langle\psi|P|\psi\rangle|^4$ (63) and $\|\psi\|^4_{\tilde T,\mathrm{Cl}_n,4}=\frac{24(7-4\sqrt3)(d-8)}{d(d-1)(d+1)(d+2)(d+4)}P_2(\psi)+C_4$ (64), $C_4$ the constant (E116); every pure stabilizer state $\varphi$ has $P_2(\varphi)=1$, and $C^4_{\tilde T,\mathrm{Cl}_n,4}=\frac{24(7-4\sqrt3)(d-8)}{d(d-1)(d+1)(d+2)(d+4)}+C_4$ (65).
--
--   Differences from the source:
--   - encoding: n-qubit triangle witness T = (I+X−Y+Z)/(1+√3) ⊗ |0^{n−1}⟩⟨0^{n−1}| (62) → n ≥ 1 (triangleOp n on qubit 0 and the last n−1 qubits); reason: T is only defined for n ≥ 1
--   - encoding: n-qubit Hilbert space, d = 2^n → basis Fin n → Fin 2 (published FermiCap.Gaussian.Qubits), qubit 0 the first factor; reason: relabelling of the computational basis
--   - encoding: Haar measure of Cl_n (normalizer of the Pauli group in U(d), containing all global phases) → haarProb (clifford n); reason: the normalizer of a finite set is closed; global phases do not change Tr(U†OUρ)
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
--   - encoding: (C^d)^{⊗4}, P^{(4)}_π, p_λ, q_λ, p̂_λ, q̂_λ, χ_λ, d_λ, D^±_λ → Fin 4 → Qubits n, permOp, pMom, qMom, pHat, qHat (character sums (E16)), chi (Table II), spechtDim, dPlus, dMinus (Table I); reason: the paper's definitions; π is any permutation of cycle type λ
--   - encoding: real-valued identity → stated in ℂ (real quantities cast); reason: the right-hand side is a sum of complex traces that is real; equality in ℂ is the same statement
--   - encoding: pure state ψ = |ψ⟩⟨ψ| → proj ψ for a unit vector ψ; reason: same objects
-- source:
--   arXiv:2606.27105v1, Corollary 2, p. 11

import Mathlib
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian Part4


/-- **Corollary 2** (pure-state reduction of the WE 4-criterion with triangle witness for qubit
magic), arXiv:2606.27105v1, p. 11. For `n ≥ 1`, `d = 2^n` and a pure state `ψ`, the Pauli fourth
moment satisfies `P_2(ψ) = d Tr(Qψ^{⊗4}) = d⁻¹ Σ_P |⟨ψ|P|ψ⟩|⁴` (63), and
`‖ψ‖⁴_{T̃,Cl_n,4} = 24(7−4√3)(d−8)/(d(d−1)(d+1)(d+2)(d+4)) P_2(ψ) + C_4` (64) with `C_4` the
constant (E116); every pure stabilizer state `φ` has `P_2(φ) = 1`, and
`C⁴_{T̃,Cl_n,4} = 24(7−4√3)(d−8)/(d(d−1)(d+1)(d+2)(d+4)) + C_4` (65). -/
theorem corollary_2 (n : ℕ) (hn : 1 ≤ n) :
    let d : ℂ := (2 : ℂ) ^ n
    let s : ℂ := (Real.sqrt 3 : ℂ)
    let C4 : ℂ := (-3200 + 1856 * s + 3400 * d - 1968 * s * d + 862 * d ^ 2 - 496 * s * d ^ 2 +
        103 * d ^ 3 - 60 * s * d ^ 3 + 10 * d ^ 4 - 4 * s * d ^ 4 + d ^ 5) /
      (d * (d - 1) * (d + 1) * (d + 2) * (d + 4))
    (∀ ψ : Qubits n → ℂ, IsUnitVec ψ →
      ((pauliFourth ψ : ℝ) : ℂ) = d * (pauliQ n * tensorPow (proj ψ) 4).trace ∧
      ((weMoment (triangleStd n) (clifford n) 4 (proj ψ) : ℝ) : ℂ) =
          24 * (7 - 4 * s) * (d - 8) / (d * (d - 1) * (d + 1) * (d + 2) * (d + 4)) * ((pauliFourth ψ : ℝ) : ℂ) + C4) ∧
    (∀ φ : Qubits n → ℂ, IsUnitVec φ → proj φ ∈ stabPure n → pauliFourth φ = 1) ∧
    (((weThreshold (triangleStd n) (clifford n) 4 (stab n) ^ 4 : ℝ) : ℂ) =
        24 * (7 - 4 * s) * (d - 8) / (d * (d - 1) * (d + 1) * (d + 2) * (d + 4)) + C4) := by sorry

end WitnessExpansion
