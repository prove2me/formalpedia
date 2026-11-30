-- Prove2me | solution 1 for DirichletTransform.mem_carlsonResolventDomain_of_mem_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:56:04.562329+00:00
-- url     : https://prove2.me/submissions/e50bb99a-d217-4aeb-8e73-f168faed6089

module
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Theorems.hex_7c.hex_d7.Thm_DirichletTransform_mem_carlsonResolventDomain_of_not_mem_convexHull


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {c s : ℂ} {R : ℝ} {z : ι → ℂ}
    (hz : Set.range z ⊆ ball c R) (hs : s ∈ sphere c R) :
    (s, z) ∈ carlsonResolventDomain := by
  apply mem_carlsonResolventDomain_of_not_mem_convexHull
  intro h
  have hl := mem_ball.mp (convexHull_min hz (convex_ball c R) h)
  have he := mem_sphere.mp hs
  linarith
end DirichletTransform
