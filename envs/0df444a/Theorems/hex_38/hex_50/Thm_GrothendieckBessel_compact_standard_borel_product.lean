-- Prove2me | Theorems.hex_38.hex_50.Thm_GrothendieckBessel_compact_standard_borel_product
-- name    : GrothendieckBessel.compact_standard_borel_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:19:16.481345+00:00
-- url     : https://prove2.me/theorems/38502f0f-1584-529c-8060-9ea95a5a56cb
-- title:
--   Grothendieck Bessel: compact standard borel product
-- statement:
--   Compact standard Borel structure for the product `closedDisk^J`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L50-L54
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L50-L54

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

theorem GrothendieckBessel.compact_standard_borel_product
    (J : Type*) [Countable J] :
    CompactSpace (ClosedComplexUnitDiskProduct J) ∧
      StandardBorelSpace (ClosedComplexUnitDiskProduct J) := by sorry
