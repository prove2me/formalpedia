-- Prove2me | Theorems.hex_2d.hex_8c.Thm_Auto_aux_continuousAt_standardBumpIntervalDensity_offBoundary
-- name    : Auto.aux_continuousAt_standardBumpIntervalDensity_offBoundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:46.228157+00:00
-- url     : https://prove2.me/theorems/2d8c52b2-7565-4ffc-bee4-69d2b57dcd1a
-- title:
--   Auto: aux continuous At standard Bump Interval Density off Boundary
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this records that an interval density is continuous away
--   from its two endpoints.  It supplies the dominated-convergence proof of continuity for the first
--   finite convolution density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2244-L2270
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2244-L2270

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_continuousAt_standardBumpIntervalDensity_offBoundary (r z : ℝ)
    (hlo : z ≠ -r) (hhi : z ≠ r) :
    ContinuousAt (aux_standardBumpIntervalDensity r) z := by sorry
