-- Prove2me | Theorems.hex_20.hex_0c.Thm_TypeDensity_dilate_mul
-- name    : TypeDensity.dilate_mul
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T13:31:52.226994+00:00
-- url     : https://prove2.me/theorems/200c6c14-6ab1-4f51-ba77-179f76877834
-- title:
--   The dilation is multiplicative.
-- statement:
--   The dilation is multiplicative.
-- source:
--   TypeDensity/Reciprocity/Quantum.lean#L612-L613

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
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

theorem TypeDensity.dilate_mul (f g : Ser) : dilate (f * g) = dilate f * dilate g := by sorry
