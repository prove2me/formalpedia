-- Prove2me | Theorems.hex_29.hex_34.Thm_EisertEntQIT_Transformations_proposition_3_16
-- name    : EisertEntQIT.Transformations.proposition_3_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:19.716356+00:00
-- url     : https://prove2.me/theorems/2934828d-18f2-5fff-95bf-51eb4a3766d6
-- title:
--   Proposition 3.16 (corrected: false as printed; a counterexample is stated) — catalysis can help for arbitrarily close pure states
-- statement:
--   The book claims: for all $|\psi\rangle\in\mathcal H$ and all $|\tilde\psi\rangle\in\mathcal K$ there is $\delta>0$ such that for every $|\varphi\rangle\in\mathcal H$ with $|\langle\psi|\varphi\rangle|^2>1-\delta$, $|\psi\rangle\langle\psi|\not\to|\varphi\rangle\langle\varphi|$ under LOCC implies $|\psi\rangle\langle\psi|\otimes|\tilde\psi\rangle\langle\tilde\psi|\not\to|\varphi\rangle\langle\varphi|\otimes|\tilde\psi\rangle\langle\tilde\psi|$ under LOCC. The statement formalized is its refutation: for $|\psi\rangle=\sqrt{0.4}|11\rangle+\sqrt{0.25}|22\rangle+\sqrt{0.22}|33\rangle+\sqrt{0.13}|44\rangle\in\mathbb C^4\otimes\mathbb C^4$ and $|\tilde\psi\rangle=\sqrt{0.6}|11\rangle+\sqrt{0.4}|22\rangle\in\mathbb C^2\otimes\mathbb C^2$, for every $\delta>0$ there is a unit vector $|\varphi\rangle$ with $|\langle\psi|\varphi\rangle|^2>1-\delta$, $|\psi\rangle\langle\psi|\not\to|\varphi\rangle\langle\varphi|$ under LOCC, and $|\psi\rangle\langle\psi|\otimes|\tilde\psi\rangle\langle\tilde\psi|\to|\varphi\rangle\langle\varphi|\otimes|\tilde\psi\rangle\langle\tilde\psi|$ under LOCC.
--
--   Differences from the source:
--   - correction: ∀ |ψ⟩ ∀ |ψ̃⟩ ∃ δ > 0 ∀ |φ⟩ with |⟨ψ|φ⟩|² > 1 − δ: |ψ⟩⟨ψ| ↛ |φ⟩⟨φ| ⇒ |ψ⟩⟨ψ| ⊗ |ψ̃⟩⟨ψ̃| ↛ |φ⟩⟨φ| ⊗ |ψ̃⟩⟨ψ̃| under LOCC → the negation for explicit |ψ⟩ (Schmidt coefficients² 0.4, 0.25, 0.22, 0.13) and |ψ̃⟩ (0.6, 0.4): for every δ > 0 a close |φ⟩ with |ψ⟩⟨ψ| ↛ |φ⟩⟨φ| but |ψ⟩⟨ψ| ⊗ |ψ̃⟩⟨ψ̃| → |φ⟩⟨φ| ⊗ |ψ̃⟩⟨ψ̃|; reason: counterexample: |φ⟩ with squared Schmidt coefficients (0.4+3t, 0.25−4t, 0.22+4t, 0.13−3t), 0 < t < 0.00375, fails Nielsen's criterion at k = 2 (partial sum 0.65 − t < 0.65), while for the products with (0.6, 0.4) the ordering of α_iγ_j is unchanged and every partial-sum difference is a nonnegative multiple of t (staircase sums γ_1D_k + γ_2D_l with D = (3t, −t, 3t, 0) on the ordering path (1,0),(1,1),(2,1),(3,1),(3,2),(3,3),(4,3),(4,4)), so the catalysed majorization holds; |⟨ψ|φ⟩|² = (Σ √(α_iβ_i))² → 1 as t → 0. The proof's last step ("(3.90) holds if (3.91)") does not follow from order preservation. See DISPROOF.md
--   - encoding: H, K → H = ℂ⁴ ⊗ ℂ⁴, K = ℂ² ⊗ ℂ² (index Fin 4 × Fin 4, Fin 2 × Fin 2); decimals as exact fractions 2/5, 1/4, 11/50, 13/100, 3/5, 2/5; reason: a counterexample lives on specific spaces
--   - encoding: |ψ⟩⟨ψ| ⊗ |ψ̃⟩⟨ψ̃| → |φ⟩⟨φ| ⊗ |ψ̃⟩⟨ψ̃| under LOCC → LOCCReach on (H_A ⊗ K_A) ⊗ (H_B ⊗ K_B) via catTensor; reason: Alice holds H_A ⊗ K_A (p. 62)
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 3.16, p. 73

import Mathlib
import Definitions.hex_99.hex_15.Def_EisertEntQIT_Transformations_Example311

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Proposition 3.16, corrected: false as printed** (Eisert, arXiv:quant-ph/0610253v1, p. 73,
PDF 83). The book claims: for all `|ψ⟩ ∈ H` and all `|ψ̃⟩ ∈ K` there is `δ > 0` such that, for every
`|φ⟩ ∈ H` with `|⟨ψ|φ⟩|² > 1 − δ`, `|ψ⟩⟨ψ| ↛ |φ⟩⟨φ|` under LOCC implies
`|ψ⟩⟨ψ| ⊗ |ψ̃⟩⟨ψ̃| ↛ |φ⟩⟨φ| ⊗ |ψ̃⟩⟨ψ̃|` under LOCC. This is false: for
`|ψ⟩ = √0.4|11⟩ + √0.25|22⟩ + √0.22|33⟩ + √0.13|44⟩ ∈ ℂ⁴ ⊗ ℂ⁴` and
`|ψ̃⟩ = √0.6|11⟩ + √0.4|22⟩ ∈ ℂ² ⊗ ℂ²`, for every `δ > 0` there is a unit `|φ⟩` with
`|⟨ψ|φ⟩|² > 1 − δ`, `|ψ⟩⟨ψ| ↛ |φ⟩⟨φ|` under LOCC, and
`|ψ⟩⟨ψ| ⊗ |ψ̃⟩⟨ψ̃| → |φ⟩⟨φ| ⊗ |ψ̃⟩⟨ψ̃|` under LOCC. -/
theorem proposition_3_16 :
    ∀ δ : ℝ, 0 < δ → ∃ φ : EuclideanSpace ℂ (Fin 4 × Fin 4), ‖φ‖ = 1 ∧
      1 - δ < Complex.normSq
        (∑ p, conj (schmidtVec ![Real.sqrt (2 / 5), Real.sqrt (1 / 4), Real.sqrt (11 / 50),
          Real.sqrt (13 / 100)] p) * φ p) ∧
      ¬ LOCCReach (pureDensity (schmidtVec ![Real.sqrt (2 / 5), Real.sqrt (1 / 4),
          Real.sqrt (11 / 50), Real.sqrt (13 / 100)])) (pureDensity φ) ∧
      LOCCReach
        (catTensor (pureDensity (schmidtVec ![Real.sqrt (2 / 5), Real.sqrt (1 / 4),
            Real.sqrt (11 / 50), Real.sqrt (13 / 100)]))
          (pureDensity (schmidtVec ![Real.sqrt (3 / 5), Real.sqrt (2 / 5)])))
        (catTensor (pureDensity φ)
          (pureDensity (schmidtVec ![Real.sqrt (3 / 5), Real.sqrt (2 / 5)]))) := by sorry

end EisertEntQIT.Transformations
