-- Prove2me | Theorems.hex_39.hex_d8.Thm_FermionicQC_eq_10_tilde_hom
-- name    : FermionicQC.eq_10_tilde_hom
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:58.214647+00:00
-- url     : https://prove2.me/theorems/39d8d713-9e19-50d8-9b5c-fb320c36f6d9
-- title:
--   Sec. 4, Eq. (10) properties (p. 7) — Eq. (10) properties: X̃ = V⁻¹(I⊗X)V is a parity-preserving *-homomorphism extending every U₀
-- statement:
--   For operators on $k$ qubits and $\tilde X=V^{-1}(I_B\otimes X)V$, $V|n_0,\dots,n_k\rangle=|n_0+\dots+n_k,n_1,\dots,n_k\rangle$: $\tilde H$ of (9) is the parity extension of the Hadamard gate $H$; $\tilde X=I_B\otimes X$ if and only if $X$ preserves the parity; $V$ is unitary and maps $H_0$ onto $L_0=\{|0\rangle\otimes|\xi\rangle\}$; every operator $U_0$ on $H_0$ is the restriction of some $\tilde X$; $\tilde X$ preserves the parity and commutes with $\sigma^x[0]$ (hence $\tilde X=(U_0,\sigma^x[0]U_0\sigma^x[0])$); and $X\mapsto\tilde X$ is additive, homogeneous, multiplicative, commutes with $\dagger$ and maps $I$ to $I$.
--
--   Differences from the source:
--   - reading: 'This equality is actually a characteristic property of parity-preserving operators' → X̃ = I_B ⊗ X ↔ X parity-preserving; reason: a characteristic property is an equivalence
--   - encoding: X̃ = (U_0, U_1), U_1 = σ^x[0] U_0 σ^x[0] → X̃ parity-preserving and commuting with σ^x[0]; reason: these two facts are exactly the decomposition into sectors with U_1 = σ^x[0] U_0 σ^x[0]
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 4, Eq. (10) properties (p. 7)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 4, Eq. (10) properties (p. 7).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 4, Eq. (10) properties** (p. 7). For operators on `k` qubits:
`H̃` of (9) is the parity extension of the Hadamard gate; `X̃ = I_B ⊗ X` iff `X` preserves the parity (the
characteristic property); `V` is unitary and maps `H_0` onto `L_0 = {|0⟩ ⊗ ξ}`; every operator on `H_0` is the
restriction of some `X̃`; `X̃` preserves the parity and commutes with `σ^x[0]` (so `X̃ = (U_0, σ^x[0] U_0 σ^x[0])`);
and `X ↦ X̃` is a unital *-algebra homomorphism. -/
theorem eq_10_tilde_hom (k : ℕ) :
    hTilde = tildeOp (op1 hadamard) ∧
    (∀ X : Op k, tildeOp X = frontId X ↔ IsParityPreserving X) ∧
    vOp k ∈ unitary (Op (k + 1)) ∧
    (∀ ψ : Qubits (k + 1) → ℂ, ψ ∈ evenSector (k + 1) ↔ ∃ ξ : Qubits k → ℂ, vOp k *ᵥ ψ = zeroFront ξ) ∧
    (∀ U₀ : Matrix (EvenIdx (k + 1)) (EvenIdx (k + 1)) ℂ, ∃ X : Op k, restrictEven (tildeOp X) = U₀) ∧
    (∀ X : Op k, IsParityPreserving (tildeOp X) ∧
      tildeOp X * qubitApply (op1 pauliX) ![(0 : Fin (k + 1))] =
        qubitApply (op1 pauliX) ![(0 : Fin (k + 1))] * tildeOp X) ∧
    (∀ X₁ X₂ : Op k, tildeOp (X₁ + X₂) = tildeOp X₁ + tildeOp X₂) ∧
    (∀ (c : ℂ) (X : Op k), tildeOp (c • X) = c • tildeOp X) ∧
    (∀ X₁ X₂ : Op k, tildeOp (X₁ * X₂) = tildeOp X₁ * tildeOp X₂) ∧
    (∀ X : Op k, tildeOp Xᴴ = (tildeOp X)ᴴ) ∧
    tildeOp (1 : Op k) = 1 := by sorry

end FermionicQC
