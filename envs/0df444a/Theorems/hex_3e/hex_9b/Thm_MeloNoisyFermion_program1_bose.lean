-- Prove2me | Theorems.hex_3e.hex_9b.Thm_MeloNoisyFermion_program1_bose
-- name    : MeloNoisyFermion.program1_bose
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:57.685078+00:00
-- url     : https://prove2.me/theorems/3e9bcd4c-fc9c-5248-b29e-0a403a543285
-- title:
--   Feasible extensions of Program 1 are Bose-symmetric: $\bigcap_{k\ne l}\ker\Lambda_{k,l}=\mathrm{span}\{\psi^{\otimes n}\}$ and $\pi\varrho_{\rm ext}=\varrho_{\rm ext}$ (p. 9)
-- statement:
--   Let $n\ge2$. Then:
--   1. the intersection of the null spaces of all $\Lambda_{k,l}$, $k\ne l$, on $n$ copies is spanned by the vectors $\psi^{\otimes n}$, $\psi$ a unit vector with $|\psi\rangle\langle\psi|$ a pure Gaussian state;
--   2. every feasible $\varrho_{\rm ext}$ of Program 1 (for any input $\varrho$ and this $n$) is Bose-symmetric: $P_\pi\varrho_{\rm ext}=\varrho_{\rm ext}$ for every permutation $\pi\in S_n$ of the tensor factors.
--
--   Differences from the source:
--   - reading: "πϱext = ϱext where π is any permutation in Sn" → permOp π * ρext = ρext (left multiplication by the operator permuting the tensor factors) for every π; reason: as printed; since every π is quantified, the direction convention of P_π is immaterial
--   - reading: "spanned by vectors |ψ⊗n⟩ where ψ is a pure Gaussian state" → Submodule.span of vecPow n ψ for unit vectors ψ with IsPureGaussian |ψ⟩⟨ψ| (either parity); reason: a pure Gaussian state is |ψ⟩⟨ψ| for a unit vector ψ; phases do not change the span
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: C_2m ⊗ C_2m and C_2m^{⊗n} (pp. 8–11) → ordinary Kronecker tensor products: two copies on Qubits m × Qubits m (⊗ₖ), n copies on Fin n → Qubits m (coordinate k = tensor factor k + 1); Λ = Σ_i c_i ⊗ c_i, Λ_{k,l} = Σ_i c_i^{(k)} c_i^{(l)}, Tr_{2,…,n} = ptraceKeep 0; reason: the paper's tensor products of the 2^m-dimensional spaces are ordinary (not graded) products; Λ ρ_ext = 0 is the operator product as printed
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Feasible extensions of Program 1 are Bose-symmetric (p. 9), p. 9

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- arXiv:1208.5334v3, p. 9: for `n ≥ 2`, the intersection of the null spaces of all `Λ_{k,l}`
(`k ≠ l`) is spanned by the vectors `ψ^{⊗n}`, `ψ` a pure Gaussian state vector; and every feasible
extension of Program 1 is Bose-symmetric: `π ρ_ext = ρ_ext` for every permutation `π ∈ S_n` of
the tensor factors. -/
theorem program1_bose (m n : ℕ) (hn : 2 ≤ n) :
    (⨅ (k : Fin n) (l : Fin n) (_ : k ≠ l), LinearMap.ker (Matrix.toLin' (LambdaKL m n k l))) =
        Submodule.span ℂ {v | ∃ ψ : Qubits m → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
          IsPureGaussian (vecMulVec ψ (star ψ)) ∧ v = vecPow n ψ} ∧
      ∀ (ρ : Op m) (ρext : Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ),
        IsProgram1Feasible ρ n ρext → ∀ π : Equiv.Perm (Fin n), permOp π * ρext = ρext := by sorry

end MeloNoisyFermion
