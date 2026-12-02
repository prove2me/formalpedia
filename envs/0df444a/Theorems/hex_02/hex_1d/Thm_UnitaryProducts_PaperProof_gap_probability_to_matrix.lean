-- Prove2me | Theorems.hex_02.hex_1d.Thm_UnitaryProducts_PaperProof_gap_probability_to_matrix
-- name    : UnitaryProducts.PaperProof.gap_probability_to_matrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:19:38.541369+00:00
-- url     : https://prove2.me/theorems/021d6655-4243-5c8b-b599-f71c90e171d9
-- title:
--   Paper Proof: gap probability to matrix
-- statement:
--   The matrix form of the vector-to-operator inference after Example 5.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L867-L879
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L867-L879

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.gap_probability_to_matrix {P Q U : 𝕄}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hU : U ∈ unitary 𝕄)
    {η : ℝ} (hη : 0 ≤ η)
    (hGA : ∀ ψ : EuclideanSpace ℂ (Fin (d + 1)), ‖ψ‖ = 1 →
      𝒯 P ψ = ψ →
      1 - ‖𝒯 Q (𝒯 U ψ)‖ ^ 2 ≤ η ^ 2) :
    ‖(1 - Q) * U * P‖ ≤ η := by sorry
