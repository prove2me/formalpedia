-- Prove2me | solution 1 for DirichletTransform.carlsonSimplexCLM_tangent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:13.113038+00:00
-- url     : https://prove2.me/submissions/d1e044c7-48a8-46c8-a920-68d180d2a8e9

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
theorem _root_.solution (z : ι → ℂ) (i j : ι) :
    carlsonSimplexCLM z (Pi.single i 1 - Pi.single j 1) = z i - z j := by
  simp [carlsonSimplexCLM, map_sub, Pi.single_apply, apply_ite]
end DirichletTransform
