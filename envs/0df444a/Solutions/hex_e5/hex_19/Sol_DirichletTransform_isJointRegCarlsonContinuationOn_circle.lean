-- Prove2me | solution 1 for DirichletTransform.isJointRegCarlsonContinuationOn_circle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:46:20.423865+00:00
-- url     : https://prove2.me/submissions/f3707e76-ea2f-491d-ab0f-28e5749d37e0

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
    {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) :
    IsJointRegCarlsonContinuationOn (ball c R) (iteratedDeriv n f)
      (fun p : (ι → ℂ) × (ι → ℂ) =>
        continuedRegCarlsonCauchyRepresentation n p.1 p.2 c R f) := by
  refine ⟨analyticOnNhd_continuedRegCarlsonCauchyRepresentation n hR.le
    (hf.continuousOn_ball.mono sphere_subset_closedBall), ?_⟩
  intro z hz b hb
  exact continuedRegCarlsonCauchyRepresentation_eq_native n hb hR hf
    ((subset_convexHull ℝ (Set.range z)).trans hz)
end DirichletTransform
