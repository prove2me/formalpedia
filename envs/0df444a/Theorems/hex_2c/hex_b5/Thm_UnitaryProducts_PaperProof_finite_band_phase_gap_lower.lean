-- Prove2me | Theorems.hex_2c.hex_b5.Thm_UnitaryProducts_PaperProof_finite_band_phase_gap_lower
-- name    : UnitaryProducts.PaperProof.finite_band_phase_gap_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:38:10.315663+00:00
-- url     : https://prove2.me/theorems/2cb5723e-c5ca-5f5f-a4b9-411e67eba7fd
-- title:
--   Paper Proof: finite band phase gap lower
-- statement:
--   The band/complement minimum of the pointwise angular-gap estimate in §1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L183-L193
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L183-L193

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

theorem UnitaryProducts.PaperProof.finite_band_phase_gap_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) (hR : Sᶜ.Nonempty)
    {w γ : ℝ} (hwidth : ∀ i j, |θ i - θ j| ≤ w)
    (hgap : ∀ i ∈ S, ∀ j ∈ Sᶜ, γ ≤ |θ i - θ j|) :
    min (2 * π - w) γ ≤ S.inf' hS (fun i ↦ Sᶜ.inf' hR
      (fun j ↦ angularDistance (θ i) (θ j))) := by sorry
