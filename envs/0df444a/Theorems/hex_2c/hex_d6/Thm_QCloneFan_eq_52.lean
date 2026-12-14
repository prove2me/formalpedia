-- Prove2me | Theorems.hex_2c.hex_d6.Thm_QCloneFan_eq_52
-- name    : QCloneFan.eq_52
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:43.743742+00:00
-- url     : https://prove2.me/theorems/2cd6e68e-8d2b-5234-bc3e-10620624c5b1
-- title:
--   Eqs. (47)-(52) — Bužek–Hillery cloner: output (49), single copies (2/3)|ψ⟩⟨ψ| + I/6, F₁ = 5/6, F₂ = 2/3 (corrected: F₂ uses ρ_out)
-- statement:
--   For every qubit `|ψ⟩ = a|0⟩ + b|1⟩`, the cloner (47)-(48) followed by the trace over the ancilla gives (49) `ρ_out = (2/3)|ψψ⟩⟨ψψ| + (1/6)(|ψψ⊥⟩ + |ψ⊥ψ⟩)(⟨ψψ⊥| + ⟨ψ⊥ψ|)`, `|ψ⊥⟩ = b*|0⟩ − a*|1⟩`; (50) both single copies `ρ₁ = ρ₂ = (2/3)|ψ⟩⟨ψ| + (1/6)I`; (51) `F₁ = ⟨ψ|ρ₁|ψ⟩ = 5/6`; and (52) the global fidelity `⟨ψψ|ρ_out|ψψ⟩ = 2/3`.
--
--   Differences from the source:
--   - correction: (52) F₂ = ⊗²⟨ψ|ρ₁|ψ⟩⊗² → ⟨ψψ|ρ_out|ψψ⟩ with the two-qubit output (49); reason: ρ₁ is a one-qubit state; the text defines F₂ as the "two copies fidelity (global fidelity)" of the output (49)
--   - encoding: U on arbitrary inputs a|0⟩ + b|1⟩ → the linear extension of (47)-(48) from |0⟩|0⟩|0⟩_R, |1⟩|0⟩|0⟩_R; reason: the text applies U "by following the above cloning transformation" by linearity
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.A, Eqs. (47)-(52), p. 18

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.A, Eqs. (47)-(52)** (arXiv:1301.2956v4, pp. 18-19; Bužek–Hillery). For every qubit
`|ψ⟩ = a|0⟩ + b|1⟩`, the cloner (47)-(48) followed by the trace over the ancilla gives
(49) `ρ_out = (2/3)|ψψ⟩⟨ψψ| + (1/6)(|ψψ⊥⟩ + |ψ⊥ψ⟩)(⟨ψψ⊥| + ⟨ψ⊥ψ|)`, `|ψ⊥⟩ = b*|0⟩ − a*|1⟩`;
(50) both single copies `ρ₁ = ρ₂ = (2/3)|ψ⟩⟨ψ| + (1/6)I`; (51) `F₁ = ⟨ψ|ρ₁|ψ⟩ = 5/6`; and
(52) the global fidelity `⟨ψψ|ρ_out|ψψ⟩ = 2/3`. -/
theorem eq_52 (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) :
    let ρout := QAlgorithms.traceRight (ketbra (bhOut ψ) (bhOut ψ))
    let ψψ := tens ψ ψ
    let w : Fin 2 × Fin 2 → ℂ := fun p => tens ψ (perpQubit ψ) p + tens (perpQubit ψ) ψ p
    ρout = (2 / 3 : ℂ) • ketbra ψψ ψψ + (1 / 6 : ℂ) • ketbra w w ∧
    QAlgorithms.traceRight ρout =
      (2 / 3 : ℂ) • ketbra ψ ψ + (1 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    QAlgorithms.traceLeft ρout =
      (2 / 3 : ℂ) • ketbra ψ ψ + (1 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    expect (QAlgorithms.traceRight ρout) ψ = 5 / 6 ∧
    expect ρout ψψ = 2 / 3 := by sorry

end QCloneFan
