-- Prove2me | solution 1 for UnitaryProducts.PaperProof.NonnegativeSeries.hasDerivWithinAt_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:15.584169+00:00
-- url     : https://prove2.me/submissions/e3978d1b-04b0-4fac-a27b-21c9e011aed2

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_7b.hex_47.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_analytic
public import Theorems.hex_df.hex_72.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_hasDerivAt_line
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.PaperProof
namespace NonnegativeSeries
theorem _root_.solution {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {f : ℝ → A} {fd : A} {S : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f fd S s) (ha : ‖f s‖ < 2 * π) :
    HasDerivWithinAt (fun t ↦ algebraSeries c (f t))
      (∑' n, (c n : ℂ) • cubicPowDerivative (f s) fd n) S s := by
  have hdiff := (hc.analytic (A := A) _ (mem_ball_zero_iff.mpr ha)).differentiableAt
  have hline : HasDerivAt (fun z : ℂ ↦ f s + z • fd) fd 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const fd).const_add (f s)
  have hbase : HasFDerivAt (algebraSeries c : A → A)
      (fderiv ℂ (algebraSeries c) (f s)) (f s + (0 : ℂ) • fd) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have hcomp := hbase.comp_hasDerivAt 0 hline
  have hvalue := hcomp.unique (hc.hasDerivAt_line (b := fd) ha)
  have hreal : HasDerivWithinAt (fun t ↦ algebraSeries c (f t))
      (((fderiv ℂ (algebraSeries c) (f s)).restrictScalars ℝ) fd) S s :=
    ((hdiff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt s hf).congr (fun _ _ ↦ rfl) rfl
  refine hreal.congr_deriv ?_
  simpa using hvalue
end NonnegativeSeries
end UnitaryProducts.PaperProof
