-- Prove2me | Theorems.hex_12.hex_f9.Thm_TypeDensity_tri_chooseTwo
-- name    : TypeDensity.tri_chooseTwo
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T13:29:53.315982+00:00
-- url     : https://prove2.me/theorems/12f9b15e-9e2e-48f7-b2b4-ba5b9b298bee
-- title:
--   `tri d = chooseTwo d + d`.
-- statement:
--   `tri d = chooseTwo d + d`.
-- source:
--   TypeDensity/Formula/StateCombinatorics.lean#L396-L405

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.tri_chooseTwo (d : ℕ) :
    tri d = chooseTwo d + d := by sorry
