-- Prove2me | Theorems.hex_44.hex_7d.Thm_UnitaryProducts_PaperProof_internal_phase_gap
-- name    : UnitaryProducts.PaperProof.internal_phase_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:41.958441+00:00
-- url     : https://prove2.me/theorems/447d195b-5664-56c2-9400-ee3af4b96c84
-- title:
--   Paper Proof: internal phase gap
-- statement:
--   Between two real spectral points, the eigenphase-free open intervals
--   are exactly the spectrum-free intervals of the Hermitian logarithm. Thus
--   consecutive eigenvalues give the same internal gaps on the circle.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L119-L130
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L119-L130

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

theorem UnitaryProducts.PaperProof.internal_phase_gap {H : 𝕄} (hH : H.IsHermitian) {w x y : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ i j, |hH.eigenvalues i - hH.eigenvalues j| ≤ w)
    (hx : x ∈ spectrum ℝ H) (hy : y ∈ spectrum ℝ H) :
    (∀ θ ∈ Ioo x y, Complex.exp (-I * (θ : ℂ)) ∉ spectrum ℂ (evol H 1)) ↔
      ∀ θ ∈ Ioo x y, θ ∉ spectrum ℝ H := by sorry
