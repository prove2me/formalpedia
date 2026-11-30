-- Prove2me | solution 1 for DirichletTransform.ContDiffNearStdSimplex.of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:56.51371+00:00
-- url     : https://prove2.me/submissions/1359cdc6-e0df-4a25-a2bb-98e87ff73a0c

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace ContDiffNearStdSimplex
theorem _root_.solution {N M : ℕ} (hNM : N ≤ M)
    {f : (ι → ℝ) → ℂ} (hf : ContDiffNearStdSimplex M f) :
    ContDiffNearStdSimplex N f := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  exact ⟨U, hU, hsub, hf.of_le (by exact_mod_cast hNM)⟩
end ContDiffNearStdSimplex
end DirichletTransform
