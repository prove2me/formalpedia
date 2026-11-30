-- Prove2me | Theorems.hex_1f.hex_ce.Thm_GrothendieckBessel_finite_moment_constraints_nonempty
-- name    : GrothendieckBessel.finite_moment_constraints_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:37.017757+00:00
-- url     : https://prove2.me/theorems/1fcef24c-6615-59e8-9324-1161eb0759df
-- title:
--   Grothendieck Bessel: finite moment constraints nonempty
-- statement:
--   Finite satisfiability of moment constraints, obtained by applying the finite
--   Olevskii black box to the coordinates appearing in the finite set of pairs and
--   pushing the restricted unit-interval measure forward to the full disk product.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L304-L348
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L304-L348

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

theorem GrothendieckBessel.finite_moment_constraints_nonempty
    {J : Type*} [Countable J] [DecidableEq J]
    (h : J → J → ℂ)
    (hh : FiniteHermitianPositiveContraction h)
    (S : Finset (J × J)) :
    (⋂ p ∈ S, momentConstraint h p.1 p.2).Nonempty := by sorry
