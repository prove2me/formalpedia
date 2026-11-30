-- Prove2me | solution 1 for DirichletTransform.carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:55:39.528783+00:00
-- url     : https://prove2.me/submissions/e7e0e3aa-0171-4b9d-af57-d6be4747c6c5

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull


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
    {z : ι → ℂ} (hz : z ∈ carlsonTVariableDomain)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    carlsonAffineForm z u ≠ 0 := by
  intro hzero
  apply hz
  rw [← hzero]
  exact carlsonAffineForm_mem_convexHull z hu
end DirichletTransform
