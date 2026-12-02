-- Prove2me | Theorems.hex_21.hex_43.Thm_UnitaryProducts_PaperProof_angularDistance_eq_of_phase_eq
-- name    : UnitaryProducts.PaperProof.angularDistance_eq_of_phase_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:48.693853+00:00
-- url     : https://prove2.me/theorems/21439f07-1ee4-5180-b377-7e9fb217ad08
-- title:
--   Paper Proof: angular Distance eq of phase eq
-- statement:
--   Angular distance depends only on the two unit phases, not their representatives.
--   Mathlib identifies equal exponentials by an integer period; reduction modulo that
--   period leaves the representative defining `angularDistance` unchanged.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L25-L43
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L25-L43

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.angularDistance_eq_of_phase_eq {θ φ x y : ℝ}
    (hθ : Complex.exp (-I * (θ : ℂ)) = Complex.exp (-I * (x : ℂ)))
    (hφ : Complex.exp (-I * (φ : ℂ)) = Complex.exp (-I * (y : ℂ))) :
    angularDistance θ φ = angularDistance x y := by sorry
