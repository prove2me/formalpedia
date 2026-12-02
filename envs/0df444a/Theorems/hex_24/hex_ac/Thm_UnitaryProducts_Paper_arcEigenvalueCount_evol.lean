-- Prove2me | Theorems.hex_24.hex_ac.Thm_UnitaryProducts_Paper_arcEigenvalueCount_evol
-- name    : UnitaryProducts.Paper.arcEigenvalueCount_evol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:33:24.952147+00:00
-- url     : https://prove2.me/theorems/24ac4b41-e8d4-5fd2-aa0b-a25ae43892ac
-- title:
--   Paper: arc Eigenvalue Count evol
-- statement:
--   The arc count of `e^{-iΛ}` is the number of indices `i` whose phase `e^{-iλ_i}` lies on
--   the open arc `{e^{-iθ} : α < θ < β}`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/TrackedBandMultiplicity.lean#L65-L75
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/TrackedBandMultiplicity.lean#L65-L75

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_9b.hex_c5.Def_UnitaryProducts_Walks_TrackedBandMultiplicity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open Classical

theorem UnitaryProducts.Paper.arcEigenvalueCount_evol (Λ : 𝕄) (hΛ : Λ.IsHermitian) (α β : ℝ) :
    arcEigenvalueCount (UnitaryProducts.evol Λ 1) α β =
      (Finset.univ.filter (fun i ↦ ∃ θ ∈ Ioo α β,
        Complex.exp (-I*(θ:ℂ)) = Complex.exp (-I*(hΛ.eigenvalues i:ℂ)))).card := by sorry
