-- Prove2me | Theorems.hex_1d.hex_dd.Thm_QCloneFan_eq_46
-- name    : QCloneFan.eq_46
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:03.974165+00:00
-- url     : https://prove2.me/theorems/1dddad12-031d-52c9-9b34-78fcfe027ac7
-- title:
--   Eq. (46) — measure-and-prepare in a random basis has average fidelity 2/3
-- statement:
--   Measuring the qubit `|a⟩` (unit Bloch vector `a`) in a uniformly random basis `{|±b⟩}` and duplicating the outcome gives average fidelity `∫_{S²} (p₊F₊ + p₋F₋) db = 1/2 + (1/2)∫_{S²} (a·b)² db = 2/3`, where `p_± = |⟨a|±b⟩|² = Tr(ρ_a ρ_{±b})`, `F_± = |⟨a|±b⟩|²` and `db` is the normalized surface measure.
--
--   Differences from the source:
--   - encoding: ∫_{S²} … d b over random bases → integral against the surface measure of the unit sphere of ℝ³ normalized to total mass 1; reason: a uniformly random basis direction
--   - encoding: p_± = (1 ± a·b)/2, F_± = |⟨a|±b⟩|² → both written Tr(ρ_a ρ_{±b}) with ρ_r = (I + r·σ)/2; reason: for pure qubit states |⟨a|±b⟩|² = Tr(ρ_aρ_{±b}) = (1 ± a·b)/2
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.A, Eq. (46), p. 18

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.A, Eq. (46)** (arXiv:1301.2956v4, p. 18). Measuring the qubit `|a⟩` (unit Bloch
vector `a`) in a uniformly random basis `{|±b⟩}` and duplicating the outcome gives average fidelity
`∫_{S²} (p₊F₊ + p₋F₋) db = 1/2 + (1/2)∫_{S²} (a·b)² db = 2/3`, where
`p_± = |⟨a|±b⟩|² = Tr(ρ_a ρ_{±b})`, `F_± = |⟨a|±b⟩|²` and `db` is the normalized surface measure. -/
theorem eq_46 (a : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ = 1) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    let σ := (μ Set.univ)⁻¹ • μ
    let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun b => (blochState a * blochState b).trace.re
    let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun b => (blochState a * blochState b).trace.re
    (∫ b, (p (b : EuclideanSpace ℝ (Fin 3)) * F b + p (-(b : EuclideanSpace ℝ (Fin 3))) *
        F (-(b : EuclideanSpace ℝ (Fin 3)))) ∂σ) =
      1 / 2 + 1 / 2 * ∫ b, (∑ i, a i * (b : EuclideanSpace ℝ (Fin 3)) i) ^ 2 ∂σ ∧
    (∫ b, (p (b : EuclideanSpace ℝ (Fin 3)) * F b + p (-(b : EuclideanSpace ℝ (Fin 3))) *
        F (-(b : EuclideanSpace ℝ (Fin 3)))) ∂σ) = 2 / 3 := by sorry

end QCloneFan
