-- Prove2me | Theorems.hex_30.hex_54.Thm_GrothendieckBessel_ClosedComplexUnitDisk_norm_coe_le_one
-- name    : GrothendieckBessel.ClosedComplexUnitDisk.norm_coe_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:33.51416+00:00
-- url     : https://prove2.me/theorems/305437f7-029f-5371-ba8e-5671aa4c257c
-- title:
--   Closed Complex Unit Disk: norm coe le one
-- statement:
--   Coercions from the closed unit disk have norm at most one.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L37-L39
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L37-L39

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel

theorem GrothendieckBessel.ClosedComplexUnitDisk.norm_coe_le_one (z : ClosedComplexUnitDisk) :
    ‖(z : ℂ)‖ ≤ 1 := by sorry
