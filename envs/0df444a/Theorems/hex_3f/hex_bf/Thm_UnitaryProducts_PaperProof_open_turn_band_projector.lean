-- Prove2me | Theorems.hex_3f.hex_bf.Thm_UnitaryProducts_PaperProof_open_turn_band_projector
-- name    : UnitaryProducts.PaperProof.open_turn_band_projector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:26.910647+00:00
-- url     : https://prove2.me/theorems/3fbf8adc-4daf-5f6c-825e-55ed2c118230
-- title:
--   Paper Proof: open turn band projector
-- statement:
--   In the open turn supplied by Theorem 4.7, selecting eigenvectors by membership
--   of their exponential phases in the walk band is exactly the interval projector.
--   It is orthogonal and commutes with every half-step phase of the logarithm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L85-L107
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L85-L107

module
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_f7.hex_de.Def_UnitaryProducts_PaperProof_CorWalkLeakage
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
omit [NeZero d]

theorem UnitaryProducts.PaperProof.open_turn_band_projector {A : 𝕄} (hA : A.IsHermitian) {α β : ℝ}
    (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π))
    (hβ : β < α + 2 * π) :
    let B := {x : ℝ | ∃ θ ∈ Ioo α β,
      Complex.exp (-I * (θ : ℂ)) = Complex.exp (-I * (x : ℂ))}
    specProj hA B = specProj hA (Ioo α β) ∧
      IsStarProjection (specProj hA B) ∧
      ∀ t : ℝ, Commute (specProj hA B) (evol A t) := by sorry
