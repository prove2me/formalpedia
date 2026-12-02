-- Prove2me | Theorems.hex_41.hex_70.Thm_UnitaryProducts_PaperProof_between_periods_phase_gap
-- name    : UnitaryProducts.PaperProof.between_periods_phase_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:56.68415+00:00
-- url     : https://prove2.me/theorems/4170d947-1fa4-55eb-8103-9b894ce6f96a
-- title:
--   Paper Proof: between periods phase gap
-- statement:
--   The remaining circular gap runs from the greatest eigenvalue to the
--   least eigenvalue in the next period; its length is at least `2π - w`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L134-L158
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L134-L158

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.between_periods_phase_gap {H : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ i j, |hH.eigenvalues i - hH.eigenvalues j| ≤ w) :
    Complex.exp (-I * ((-spectralBottom (-H) : ℝ) : ℂ)) ∈ spectrum ℂ (evol H 1) ∧
    Complex.exp (-I * ((spectralBottom H + 2 * π : ℝ) : ℂ)) ∈ spectrum ℂ (evol H 1) ∧
    (∀ θ ∈ Ioo ((-spectralBottom (-H))) (spectralBottom H + 2 * π),
      Complex.exp (-I * (θ : ℂ)) ∉ spectrum ℂ (evol H 1)) ∧
    0 < spectralBottom H + 2 * π - (-spectralBottom (-H)) ∧
    2 * π - w ≤ spectralBottom H + 2 * π - (-spectralBottom (-H)) := by sorry
