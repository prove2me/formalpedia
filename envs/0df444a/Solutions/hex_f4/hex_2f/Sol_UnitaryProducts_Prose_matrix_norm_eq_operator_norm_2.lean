-- Prove2me | solution 2 for UnitaryProducts.Prose.matrix_norm_eq_operator_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:42.692804+00:00
-- url     : https://prove2.me/submissions/2ecdcca5-6e00-42bf-ae30-8191e1c87f14

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
theorem solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A‖ = ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A‖ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
