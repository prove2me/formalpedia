-- Prove2me | Theorems.hex_27.hex_fa.Thm_QCloneFan_no_cloning_inner_product
-- name    : QCloneFan.no_cloning_inner_product
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:04:02.701898+00:00
-- url     : https://prove2.me/theorems/27fafd52-6ba6-5ce4-86dd-f25c10b260c6
-- title:
--   Sec. II.A, proof (2) — a unitary cloning ϕ and ψ forces ⟨ψ|ϕ⟩ = ⟨ψ|ϕ⟩², so ⟨ψ|ϕ⟩ = 0 or ψ = ϕ
-- statement:
--   If a unitary `U` on `H ⊗ H` (input and blank) copies two unit vectors from a fixed unit blank `s`, `U(ϕ ⊗ s) = ϕ ⊗ ϕ` and `U(ψ ⊗ s) = ψ ⊗ ψ`, then `⟨ψ|ϕ⟩ = ⟨ψ|ϕ⟩²`, so `⟨ψ|ϕ⟩` is `0` (orthogonal states) or `1`, and in the second case the two states are the same.
--
--   Differences from the source:
--   - reading: "⟨ψ|ϕ⟩ is either 0 or 1 … if 1, the two states are the same" → ⟨ψ|ϕ⟩ = ⟨ψ|ϕ⟩² and (⟨ψ|ϕ⟩ = 0 or (⟨ψ|ϕ⟩ = 1 and ψ = ϕ)); reason: for unit vectors an overlap equal to 1 forces equality of the vectors
--   - encoding: cloning machine U of proof (2) → a unitary matrix on H ⊗ H (input and blank), H finite; reason: proof (2) uses the unitary on input and blank only
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. II.A, proof (2) (inner-product argument), p. 8

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. II.A, proof (2)** (arXiv:1301.2956v4, p. 8; Yuen). If a unitary `U` on `H ⊗ H` (input and
blank) copies two unit vectors from a fixed unit blank `s`, `U(ϕ ⊗ s) = ϕ ⊗ ϕ` and
`U(ψ ⊗ s) = ψ ⊗ ψ`, then `⟨ψ|ϕ⟩ = ⟨ψ|ϕ⟩²`, so `⟨ψ|ϕ⟩` is `0` (orthogonal states) or `1`, and in
the second case the two states are the same. -/
theorem no_cloning_inner_product {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix (H × H) (H × H) ℂ) (hU : U ∈ Matrix.unitaryGroup (H × H) ℂ)
    (s ϕ ψ : H → ℂ) (hs : IsUnitVec s) (hϕ : IsUnitVec ϕ) (hψ : IsUnitVec ψ)
    (hUϕ : U *ᵥ tens ϕ s = tens ϕ ϕ) (hUψ : U *ᵥ tens ψ s = tens ψ ψ) :
    braket ψ ϕ = braket ψ ϕ ^ 2 ∧ (braket ψ ϕ = 0 ∨ (braket ψ ϕ = 1 ∧ ψ = ϕ)) := by sorry

end QCloneFan
