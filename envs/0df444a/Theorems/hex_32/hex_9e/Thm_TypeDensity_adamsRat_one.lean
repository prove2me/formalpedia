-- Prove2me | Theorems.hex_32.hex_9e.Thm_TypeDensity_adamsRat_one
-- name    : TypeDensity.adamsRat_one
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T13:31:13.212174+00:00
-- url     : https://prove2.me/theorems/329ec0e0-5d7c-481c-8164-61b2c8952c3c
-- title:
--   `ψ_1` is the identity of `ℚ(q)`.
-- statement:
--   `ψ_1` is the identity of `ℚ(q)`.
-- source:
--   TypeDensity/Reciprocity/Defs.lean#L331-L336

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.adamsRat_one (f : RatFunc ℚ) : adamsRat 1 f = f := by sorry
