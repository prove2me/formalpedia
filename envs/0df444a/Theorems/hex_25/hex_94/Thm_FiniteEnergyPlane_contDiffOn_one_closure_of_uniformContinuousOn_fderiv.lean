-- Prove2me | Theorems.hex_25.hex_94.Thm_FiniteEnergyPlane_contDiffOn_one_closure_of_uniformContinuousOn_fderiv
-- name    : FiniteEnergyPlane.contDiffOn_one_closure_of_uniformContinuousOn_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T10:48:18.572714+00:00
-- url     : https://prove2.me/theorems/2594a67e-572e-57e6-b78b-0849114f837d
-- title:
--   A map with uniformly continuous derivative on a convex open set is C¹ on its closure
-- statement:
--   Let $E$ be a real normed space, $F$ a complete real normed space, and $s\subseteq E$ a convex open set. Let $f:E\to F$ be differentiable on $s$ and continuous within $s$ at every point of the closure $\bar s$. Suppose the derivative $Df:s\to\mathcal L(E,F)$ is uniformly continuous on $s$. Then $f$ is of class $C^1$ on $\bar s$.
--
--   Role: turns interior differentiability with uniformly continuous derivative into $C^1$ regularity up to the boundary, in the sense of derivatives within $\bar s$.
--
--   **Formalization Note** $Df$ is `fderiv ℝ f`; the hypotheses are `Convex ℝ s`, `IsOpen s`, `DifferentiableOn ℝ f s`, `∀ y ∈ closure s, ContinuousWithinAt f s y` and `UniformContinuousOn (fderiv ℝ f) s`. The conclusion is `ContDiffOn ℝ 1 f (closure s)`.
-- source:
--   Standard (differentiability up to the boundary of convex domains)

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- `C¹` up to the boundary of a convex open set. Let `s` be a convex open subset of a real normed
space `E` and `f : E → F` with `F` a complete real normed space. Suppose `f` is differentiable on
`s`, continuous within `s` at every point of the closure of `s`, and its derivative `fderiv ℝ f` is
uniformly continuous on `s`. Then `f` is `C¹` on the closure of `s`. -/
theorem contDiffOn_one_closure_of_uniformContinuousOn_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {f : E → F} (hconv : Convex ℝ s) (hopen : IsOpen s)
    (hf : DifferentiableOn ℝ f s) (hcont : ∀ y ∈ closure s, ContinuousWithinAt f s y)
    (hu : UniformContinuousOn (fderiv ℝ f) s) :
    ContDiffOn ℝ 1 f (closure s) := by
  sorry

end FiniteEnergyPlane
