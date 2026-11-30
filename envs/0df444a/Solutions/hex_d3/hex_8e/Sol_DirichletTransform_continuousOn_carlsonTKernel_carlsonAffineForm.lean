-- Prove2me | solution 1 for DirichletTransform.continuousOn_carlsonTKernel_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:18.378594+00:00
-- url     : https://prove2.me/submissions/b09c2051-6902-4e8f-959e-25c1f44266d0

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Theorems.hex_ce.hex_6b.Thm_DirichletTransform_carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {z : ι → ℂ} (hz : z ∈ carlsonTVariableDomain) :
    ContinuousOn (fun u : ι → ℝ => carlsonTKernel (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι) := by
  intro u hu
  exact Complex.continuous_exp.continuousAt.comp_continuousWithinAt
    ((continuous_carlsonAffineForm z).continuousAt.inv₀
      (carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain hz hu)).continuousWithinAt
end DirichletTransform
