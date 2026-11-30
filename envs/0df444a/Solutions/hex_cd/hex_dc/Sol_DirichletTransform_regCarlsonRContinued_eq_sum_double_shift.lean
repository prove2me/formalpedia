-- Prove2me | solution 1 for DirichletTransform.regCarlsonRContinued_eq_sum_double_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:48:16.886392+00:00
-- url     : https://prove2.me/submissions/8d1486d5-7d6f-473b-9992-7a6ecb8d0edf

module
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_fa.hex_02.Def_Carlson_R_SmallVariable
public import Theorems.hex_1e.hex_f9.Thm_DirichletTransform_regCarlsonRContinued_add_one_eq_sum_mul_addDirichletUnit
public import Theorems.hex_b7.hex_98.Thm_DirichletTransform_regCarlsonRContinued_eq_addDirichletUnit
public import Theorems.hex_50.hex_58.Thm_DirichletTransform_regCarlsonRContinued_eq_sum_addDirichletUnit


set_option autoImplicit true
@[expose] public section
open Complex Filter ProbabilityTheory MeasureTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    regCarlsonRContinued t z hz b =
      ∑ j, addDirichletUnit b i j * (((∑ k, b k) + t) * z j - t * z i) *
        regCarlsonRContinued (t - 1) z hz (addDirichletUnit (addDirichletUnit b i) j) := by
  have h := regCarlsonRContinued_add_one_eq_sum_mul_addDirichletUnit
    (t - 1) (addDirichletUnit b i) hz
  rw [sub_add_cancel] at h
  rw [regCarlsonRContinued_eq_addDirichletUnit t b hz i, h,
    regCarlsonRContinued_eq_sum_addDirichletUnit (t - 1) (addDirichletUnit b i) hz,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring
end DirichletTransform
