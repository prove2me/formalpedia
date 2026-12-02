-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_exp_cot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:53.841192+00:00
-- url     : https://prove2.me/submissions/cef531bb-4638-4ac6-a333-25b7bed46488

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_c2.hex_9d.Thm_UnitaryProducts_Paper_corrector_entry_exp_cot


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof
theorem _root_.solution {x : ℝ} (hs : Real.sin (x / 2) ≠ 0) :
    Complex.exp (I * x / 2) * ((Real.cot (x / 2) : ℂ) - I) =
        1 / (Real.sin (x / 2) : ℂ) ∧
    Complex.exp (-(I * x / 2)) * ((Real.cot (x / 2) : ℂ) + I) =
        1 / (Real.sin (x / 2) : ℂ) := by
  have h := corrector_entry_exp_cot hs
  have hsC : (Real.sin (x / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  have hi : Complex.exp (I * x / 2) * Complex.exp (-(I * x / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  constructor
  · apply (eq_div_iff hsC).mpr
    calc
      _ = Complex.exp (I * x / 2) * Complex.exp (-(I * x / 2)) := by rw [h.1]; ring
      _ = 1 := hi
  · apply (eq_div_iff hsC).mpr
    calc
      _ = Complex.exp (I * x / 2) * Complex.exp (-(I * x / 2)) := by rw [h.2]; ring
      _ = 1 := hi
end UnitaryProducts.PaperProof
