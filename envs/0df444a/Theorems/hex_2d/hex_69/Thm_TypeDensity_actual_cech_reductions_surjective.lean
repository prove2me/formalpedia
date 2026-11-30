-- Prove2me | Theorems.hex_2d.hex_69.Thm_TypeDensity_actual_cech_reductions_surjective
-- name    : TypeDensity.actual_cech_reductions_surjective
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T13:31:08.261247+00:00
-- url     : https://prove2.me/theorems/2d69ac10-62f0-48c3-83d6-93cbe93156bc
-- title:
--   The reduction maps of the Čech source and target towers are surjective.
-- statement:
--   The reduction maps of the Čech source and target towers are surjective.
-- source:
--   TypeDensity/Blowup/Charts.lean#L989-L996

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_a3.hex_f0.Def_TypeDensity_Blowup_Directions
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_2e.hex_89.Def_TypeDensity_Surfaces_Lengths
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_a1.hex_80.Def_TypeDensity_Blowup_Charts
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PicardGroup
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.actual_cech_reductions_surjective (R : Type) [CommRing R] (t x : R) (j : ℕ) :
    Function.Surjective (cechInputReduction R t x j) ∧ Function.Surjective
        (cechOutputReduction R t x j) := by sorry
