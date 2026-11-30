-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonAssociatedRecurrenceResidual_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:48:38.05914+00:00
-- url     : https://prove2.me/submissions/50879c5c-aae5-4fc0-a7b9-0fa6e322a2fb

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_47.hex_96.Thm_DirichletTransform_analyticAt_carlsonAssociatedRecurrencePolynomial_eval
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_da.hex_43.Thm_ProbabilityTheory_regDirichletIntegral_analyticOn


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (a : ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun b ↦ carlsonAssociatedRecurrenceResidual a b z) mvBetaConvergent := by
  intro b hb
  unfold carlsonAssociatedRecurrenceResidual
  apply Finset.analyticAt_fun_sum
  intro n _
  have hsum : AnalyticAt ℂ (fun c : ι → ℂ ↦ ∑ i, c i) b :=
    Finset.analyticAt_fun_sum _ (fun i _ ↦
      (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt b)
  refine (analyticAt_carlsonAssociatedRecurrencePolynomial_eval analyticAt_const
    (hsum.sub analyticAt_const)
    (fun i ↦ (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt b) n z).mul ?_
  have hpow : ContinuousOn (fun u ↦ carlsonAffineForm z u ^ (-a - n)) (Convexity.StdSimplex.coordinateSet ℝ ι) :=
    (continuous_carlsonAffineForm z).continuousOn.cpow_const
      (fun _ hu ↦ carlsonAffineForm_mem_slitPlane hz hu)
  exact (isOpen_mvBetaConvergent.analyticOn_iff_analyticOnNhd.mp
    (regDirichletIntegral_analyticOn hpow)) b hb
end DirichletTransform
