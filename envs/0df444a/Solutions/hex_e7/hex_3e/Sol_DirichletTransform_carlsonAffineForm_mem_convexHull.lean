-- Prove2me | solution 1 for DirichletTransform.carlsonAffineForm_mem_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:58.234152+00:00
-- url     : https://prove2.me/submissions/1eebd9fc-3f58-46e7-bdd8-9df9151467fc

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : ι → ℂ) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    carlsonAffineForm z u ∈ convexHull ℝ (Set.range z) := by
  have h := affineCombination_mem_convexHull (s := Finset.univ) (v := z) (w := u)
    (fun i _ ↦ hu.1 i) hu.2
  rw [affineCombination_eq_centerMass hu.2] at h
  simpa [Finset.centerMass, hu.2, carlsonAffineForm, Complex.real_smul, mul_comm] using h
end DirichletTransform
