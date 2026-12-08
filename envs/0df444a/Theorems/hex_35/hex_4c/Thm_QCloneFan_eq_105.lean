-- Prove2me | Theorems.hex_35.hex_4c.Thm_QCloneFan_eq_105
-- name    : QCloneFan.eq_105
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:11:17.546687+00:00
-- url     : https://prove2.me/theorems/354ccfc3-579b-5d99-8a21-f8069c628554
-- title:
--   Eqs. (103)-(105) — unified 2 → 3 cloner depends on A, B, C; reductions (104), fidelities (105), 11/12 (corrected: T† in (103))
-- statement:
--   For real `c = (α, β, γ, δ, μ, ν)` and every qubit `ψ`, the `2 → 3` output `ρ = (1/2) T(|ψψ⟩⟨ψψ| ⊗ I)T†` depends only on `A = α+β`, `B = γ+μ`, `C = δ+ν` (103); its single-qubit reductions are (104) `ρ₁ = (A²+C²+AB+AC+BC)|ψ⟩⟨ψ| + (B²/2)I`, `ρ₂ = (A²+B²+AB+AC+BC)|ψ⟩⟨ψ| + (C²/2)I`, `ρ₃ = (B²+C²+AB+AC+BC)|ψ⟩⟨ψ| + (A²/2)I`; `Tr ρ = 1` iff `A²+B²+C²+AB+BC+CA = 1`; under it the fidelities are (105) `F₁ = 1 − B²/2`, `F₂ = 1 − C²/2`, `F₃ = 1 − A²/2`; and `A = B = C = 1/√6` gives `11/12`.
--
--   Differences from the source:
--   - correction: (103) ρ = ½ T(|ψψ⟩⟨ψψ| ⊗ I) T → ρ = ½ T(|ψψ⟩⟨ψψ| ⊗ I) T†; reason: as in eq_100: (104) holds with T† and fails with T for μ ≠ ν (numerical check)
--   - reading: "only three independent parameters in the final expression" → ρ depends on c only through A = α+β, B = γ+μ, C = δ+ν; reason: the claim of p. 26
--   - correction: the expanded lines of (103) → not stated term by term; ρ is its first line and (104)-(105) are stated; reason: as for (97): the regrouped display is a derivation step; its conclusions are stated
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.D, Eqs. (103)-(105), p. 26

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.D, Eqs. (103)-(105)** (arXiv:1301.2956v4, p. 26; Wang et al.), with `T†` on the
right. For real `c = (α, β, γ, δ, μ, ν)` and every qubit `ψ`, the `2 → 3` output
`ρ = (1/2) T(|ψψ⟩⟨ψψ| ⊗ I)T†` depends only on `A = α+β`, `B = γ+μ`, `C = δ+ν` (103); its single-qubit
reductions are (104) `ρ₁ = (A²+C²+AB+AC+BC)|ψ⟩⟨ψ| + (B²/2)I`, `ρ₂ = (A²+B²+AB+AC+BC)|ψ⟩⟨ψ| + (C²/2)I`,
`ρ₃ = (B²+C²+AB+AC+BC)|ψ⟩⟨ψ| + (A²/2)I`; `Tr ρ = 1` iff `A²+B²+C²+AB+BC+CA = 1`; under it the
fidelities are (105) `F₁ = 1 − B²/2`, `F₂ = 1 − C²/2`, `F₃ = 1 − A²/2`; and `A = B = C = 1/√6`
gives `11/12`. -/
theorem eq_105 (c : Fin 6 → ℝ) (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) :
    let out : (Fin 6 → ℝ) → Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := fun c =>
      (1 / 2 : ℂ) • (unifiedT c * (siteOp 0 (ketbra ψ ψ) * siteOp 1 (ketbra ψ ψ)) * (unifiedT c)ᴴ)
    let ρ := out c
    let A : ℝ := c 0 + c 1
    let B : ℝ := c 2 + c 4
    let C : ℝ := c 3 + c 5
    (∀ c' : Fin 6 → ℝ, c' 0 + c' 1 = A → c' 2 + c' 4 = B → c' 3 + c' 5 = C → out c' = ρ) ∧
    siteReduce 0 ρ = ((A ^ 2 + C ^ 2 + A * B + A * C + B * C : ℝ) : ℂ) • ketbra ψ ψ +
      ((B ^ 2 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    siteReduce 1 ρ = ((A ^ 2 + B ^ 2 + A * B + A * C + B * C : ℝ) : ℂ) • ketbra ψ ψ +
      ((C ^ 2 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    siteReduce 2 ρ = ((B ^ 2 + C ^ 2 + A * B + A * C + B * C : ℝ) : ℂ) • ketbra ψ ψ +
      ((A ^ 2 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (ρ.trace = 1 ↔ A ^ 2 + B ^ 2 + C ^ 2 + A * B + B * C + C * A = 1) ∧
    (A ^ 2 + B ^ 2 + C ^ 2 + A * B + B * C + C * A = 1 →
      expect (siteReduce 0 ρ) ψ = ((1 - B ^ 2 / 2 : ℝ) : ℂ) ∧
      expect (siteReduce 1 ρ) ψ = ((1 - C ^ 2 / 2 : ℝ) : ℂ) ∧
      expect (siteReduce 2 ρ) ψ = ((1 - A ^ 2 / 2 : ℝ) : ℂ)) ∧
    (A = 1 / Real.sqrt 6 → B = 1 / Real.sqrt 6 → C = 1 / Real.sqrt 6 →
      ∀ i : Fin 3, expect (siteReduce i ρ) ψ = 11 / 12) := by sorry

end QCloneFan
