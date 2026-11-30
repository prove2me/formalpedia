-- Prove2me | Theorems.hex_15.hex_dd.Thm_GrothendieckBessel_unitIntervalRealizedCoordinate_aestronglyMeasurable
-- name    : GrothendieckBessel.unitIntervalRealizedCoordinate_aestronglyMeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:44:46.31458+00:00
-- url     : https://prove2.me/theorems/15dd6cc5-c541-5f6a-a474-0dd4706d655c
-- title:
--   Grothendieck Bessel: unit Interval Realized Coordinate aestrongly Measurable
-- statement:
--   The Grothendieck Bessel construction uses the unit Interval Realized Coordinate aestrongly Measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/UnitIntervalRealization.lean#L41-L50
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/UnitIntervalRealization.lean#L41-L50

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
open GrothendieckBessel

theorem GrothendieckBessel.unitIntervalRealizedCoordinate_aestronglyMeasurable
    {J : Type*} [Countable J]
    {g : I → ClosedComplexUnitDiskProduct J}
    (hg_meas : Measurable g) (j : J) :
    AEStronglyMeasurable (unitIntervalRealizedCoordinate g j) (μOn unitInterval) := by sorry
