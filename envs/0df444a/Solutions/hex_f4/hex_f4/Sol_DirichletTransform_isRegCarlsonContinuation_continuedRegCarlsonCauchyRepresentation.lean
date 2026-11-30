-- Prove2me | solution 1 for DirichletTransform.isRegCarlsonContinuation_continuedRegCarlsonCauchyRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:15:07.914982+00:00
-- url     : https://prove2.me/submissions/bec3b437-2a55-4ab7-8ade-e3136e5518f3

module
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Theorems.hex_c3.hex_27.Thm_DirichletTransform_analyticOnNhd_continuedRegCarlsonCauchyRepresentation
public import Theorems.hex_ea.hex_f3.Thm_DirichletTransform_continuedRegCarlsonCauchyRepresentation_eq_native
public import Theorems.hex_05.hex_c3.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_mono


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ)
    {z : ι → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hz : Set.range z ⊆ ball c R) :
    IsRegCarlsonContinuation (iteratedDeriv n f) z
      (fun b => continuedRegCarlsonCauchyRepresentation n b z c R f) := by
  refine ⟨?_, fun b hb => continuedRegCarlsonCauchyRepresentation_eq_native n hb hR hf hz⟩
  intro b _
  exact (analyticOnNhd_continuedRegCarlsonCauchyRepresentation n hR.le
    (hf.continuousOn_ball.mono sphere_subset_closedBall) (b, z) hz).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
end DirichletTransform
