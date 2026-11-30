-- Prove2me | solution 1 for DirichletTransform.mem_carlsonTVariableDomain_of_range_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:57:11.341353+00:00
-- url     : https://prove2.me/submissions/c921a7a8-a178-4f39-be61-4e2cb6bdb945

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {H : Set ℂ}
    (hH : Convex ℝ H) (hzero : (0 : ℂ) ∉ H) {z : ι → ℂ}
    (hz : Set.range z ⊆ H) : z ∈ carlsonTVariableDomain := by
  intro hconv
  exact hzero (convexHull_min hz hH hconv)
end DirichletTransform
