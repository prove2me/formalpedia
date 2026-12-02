-- Prove2me | solution 1 for UnitaryProducts.Prose.matrix_norm_eq_operator_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:56.465854+00:00
-- url     : https://prove2.me/submissions/1386d0c3-4b41-40ae-b2ec-c4db181abeab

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
namespace UnitaryProducts.Prose
theorem _root_.solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A‖ = ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A‖ :=
  (Matrix.l2_opNorm_toEuclideanCLM A).symm
end UnitaryProducts.Prose
