-- Prove2me | Theorems.hex_23.hex_da.Thm_QCloneFan_eq_196
-- name    : QCloneFan.eq_196
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:49.784679+00:00
-- url     : https://prove2.me/theorems/23dad627-0827-58e4-ba54-bb40787fb52a
-- title:
--   Eqs. (192)-(196) — non-economic and economic phase cloners: single outputs (195), (196), fidelity 1/2 + √(1/8)
-- statement:
--   For every `φ` and `|ψ⟩ = (|0⟩ + e^{iφ}|1⟩)/√2`: the non-economic cloner (192) `|0⟩ ↦ |00⟩|0⟩_a/√2 + (|01⟩+|10⟩)|1⟩_a/2`, `|1⟩ ↦ |11⟩|1⟩_a/√2 + (|01⟩+|10⟩)|0⟩_a/2` gives both output qubits (195) `(1/√2)|ψ⟩⟨ψ| + (1/2 − √(1/8))I = [[1/2, e^{−iφ}/√8], [e^{iφ}/√8, 1/2]]`; the economic cloner (193) `|0⟩ ↦ |00⟩`, `|1⟩ ↦ (|10⟩+|01⟩)/√2` gives both output qubits (196) `[[3/4, e^{−iφ}/√8], [e^{iφ}/√8, 1/4]]`; all four fidelities equal `1/2 + √(1/8)` (194).
--
--   Differences from the source:
--   - encoding: (192), (193) on |ψ⟩ = (|0⟩ + e^{iφ}|1⟩)/√2 → their linear extensions applied to ψ; registers ((1, 2), a); reason: as in (195)-(196)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.F, Eqs. (192)-(196), p. 45

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.F, Eqs. (192)-(196)** (arXiv:1301.2956v4, pp. 45-46). For every `φ` and
`|ψ⟩ = (|0⟩ + e^{iφ}|1⟩)/√2`: the non-economic cloner (192)
`|0⟩ ↦ |00⟩|0⟩_a/√2 + (|01⟩+|10⟩)|1⟩_a/2`, `|1⟩ ↦ |11⟩|1⟩_a/√2 + (|01⟩+|10⟩)|0⟩_a/2` gives both output
qubits (195) `(1/√2)|ψ⟩⟨ψ| + (1/2 − √(1/8))I = [[1/2, e^{−iφ}/√8], [e^{iφ}/√8, 1/2]]`; the economic
cloner (193) `|0⟩ ↦ |00⟩`, `|1⟩ ↦ (|10⟩+|01⟩)/√2` gives both output qubits (196)
`[[3/4, e^{−iφ}/√8], [e^{iφ}/√8, 1/4]]`; all four fidelities equal `1/2 + √(1/8)` (194). -/
theorem eq_196 (φ : ℝ) :
    let ψ := equator φ
    let i₀ : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p =>
      (if p = ((0, 0), 0) then (1 / Real.sqrt 2 : ℂ) else 0) +
        (if p.1.1 ≠ p.1.2 ∧ p.2 = 1 then (1 / 2 : ℂ) else 0)
    let i₁ : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p =>
      (if p = ((1, 1), 1) then (1 / Real.sqrt 2 : ℂ) else 0) +
        (if p.1.1 ≠ p.1.2 ∧ p.2 = 0 then (1 / 2 : ℂ) else 0)
    let v : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p => ψ 0 * i₀ p + ψ 1 * i₁ p
    let ρ := QAlgorithms.traceRight (ketbra v v)
    let e₀ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0
    let e₁ : Fin 2 × Fin 2 → ℂ := fun p =>
      (if p = (1, 0) then (1 / Real.sqrt 2 : ℂ) else 0) + (if p = (0, 1) then (1 / Real.sqrt 2 : ℂ) else 0)
    let w : Fin 2 × Fin 2 → ℂ := fun p => ψ 0 * e₀ p + ψ 1 * e₁ p
    let R195 : Matrix (Fin 2) (Fin 2) ℂ :=
      !![1 / 2, Complex.exp (-(φ * Complex.I)) / Real.sqrt 8;
        Complex.exp (φ * Complex.I) / Real.sqrt 8, 1 / 2]
    let R196 : Matrix (Fin 2) (Fin 2) ℂ :=
      !![3 / 4, Complex.exp (-(φ * Complex.I)) / Real.sqrt 8;
        Complex.exp (φ * Complex.I) / Real.sqrt 8, 1 / 4]
    let F : ℂ := ((1 / 2 + Real.sqrt (1 / 8) : ℝ) : ℂ)
    QAlgorithms.traceRight ρ = R195 ∧ QAlgorithms.traceLeft ρ = R195 ∧
    R195 = (1 / Real.sqrt 2 : ℂ) • ketbra ψ ψ +
      ((1 / 2 - Real.sqrt (1 / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    QAlgorithms.traceRight (ketbra w w) = R196 ∧ QAlgorithms.traceLeft (ketbra w w) = R196 ∧
    expect R195 ψ = F ∧ expect R196 ψ = F := by sorry

end QCloneFan
