-- Prove2me | Theorems.hex_29.hex_27.Thm_QCloneFan_eq_178
-- name    : QCloneFan.eq_178
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:09.842513+00:00
-- url     : https://prove2.me/theorems/2927220a-4f28-5bb2-90cf-9b60e597cc05
-- title:
--   Eqs. (175)-(179) — phase-covariant 1 → M ansatz: F = (1 + η(1,M))/2; M = 2, 3 and the triplicator
-- statement:
--   For `M ≥ 2`, real `α_0, …, α_{M−1}` with `Σ α_j² = 1` and every `φ`, the phase-covariant ansatz (175) gives every output qubit the fidelity (176) `F = [1 + η(1,M)]/2` with (177) `η(1,M) = Σ_j α_j α_{M−1−j} C(M−1,j)/√(C(M,j)C(M,j+1))`. For `M = 2`, `η(1,2) = √2 α₀α₁`, maximal (`1/√2`) at `α₀ = α₁ = 1/√2`; for `M = 3`, `η(1,3) = (2/3)α₁² + (2/√3)α₀α₂` (178), whose maximum on the sphere is `2/3` at `α₁ = 1`; the triplicator (179) `|↑⟩ ↦ (|↑↑↓⟩ + |↑↓↑⟩ + |↓↑↑⟩)/√3`, `|↓⟩ ↦ (|↓↓↑⟩ + |↓↑↓⟩ + |↑↓↓⟩)/√3` has fidelity `5/6` on every output qubit.
--
--   Differences from the source:
--   - encoding: orthonormal ancilla states R_j → the standard basis of ℂ^M; α_{M−1−j} via Fin.rev; reason: any orthonormal family gives the same reduced states
--   - encoding: "the fidelity achieves the maximum", "the optimal value" → IsGreatest of η(1,2), η(1,3) over the unit sphere; reason: the maxima the text asserts
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.E, Eqs. (175)-(178), p. 43

import Mathlib
import Definitions.hex_1a.hex_83.Def_QCloneFan_PhaseCovariant

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.E, Eqs. (175)-(179)** (arXiv:1301.2956v4, p. 43; Fan et al.). For `M ≥ 2`, real
`α_0, …, α_{M−1}` with `Σ α_j² = 1` and every `φ`, the phase-covariant ansatz (175) gives every
output qubit the fidelity (176) `F = [1 + η(1,M)]/2` with (177)
`η(1,M) = Σ_j α_j α_{M−1−j} C(M−1,j)/√(C(M,j)C(M,j+1))`. For `M = 2`, `η(1,2) = √2 α₀α₁`, maximal
(`1/√2`) at `α₀ = α₁ = 1/√2`; for `M = 3`, `η(1,3) = (2/3)α₁² + (2/√3)α₀α₂` (178), whose maximum on
the sphere is `2/3` at `α₁ = 1`; the triplicator (179)
`|↑⟩ ↦ (|↑↑↓⟩ + |↑↓↑⟩ + |↓↑↑⟩)/√3`, `|↓⟩ ↦ (|↓↓↑⟩ + |↓↑↓⟩ + |↑↓↓⟩)/√3` has fidelity `5/6` on every
output qubit. -/
theorem eq_178 :
    (∀ (M : ℕ), 2 ≤ M → ∀ (α : Fin M → ℝ), ∑ j, α j ^ 2 = 1 → ∀ (φ : ℝ) (i : Fin M),
      expect (siteReduce i (QAlgorithms.traceRight
          (ketbra (ansatzOut M α φ) (ansatzOut M α φ)))) (equator φ) =
        (((1 + etaPC M α) / 2 : ℝ) : ℂ)) ∧
    (∀ α : Fin 2 → ℝ, etaPC 2 α = Real.sqrt 2 * α 0 * α 1) ∧
    IsGreatest {x | ∃ α : Fin 2 → ℝ, α 0 ^ 2 + α 1 ^ 2 = 1 ∧ x = etaPC 2 α} (1 / Real.sqrt 2) ∧
    etaPC 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] = 1 / Real.sqrt 2 ∧
    (∀ α : Fin 3 → ℝ, etaPC 3 α = 2 / 3 * α 1 ^ 2 + 2 / Real.sqrt 3 * α 0 * α 2) ∧
    IsGreatest {x | ∃ α : Fin 3 → ℝ, α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = 1 ∧ x = etaPC 3 α} (2 / 3) ∧
    etaPC 3 ![0, 1, 0] = 2 / 3 ∧
    (∀ (φ : ℝ) (i : Fin 3),
      let v : (Fin 3 → Fin 2) → ℂ := fun w => equator φ 0 * dicke 3 1 w + equator φ 1 * dicke 3 2 w
      expect (siteReduce i (ketbra v v)) (equator φ) = 5 / 6) := by sorry

end QCloneFan
