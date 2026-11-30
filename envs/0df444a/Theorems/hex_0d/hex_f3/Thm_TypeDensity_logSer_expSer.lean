-- Prove2me | Theorems.hex_0d.hex_f3.Thm_TypeDensity_logSer_expSer
-- name    : TypeDensity.logSer_expSer
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:02:22.784927+00:00
-- url     : https://prove2.me/theorems/0df36587-1fa8-4a93-9cea-23ccc2478ea4
-- title:
--   `log ∘ exp = id` on series with constant term `0`.
-- statement:
--   `log ∘ exp = id` on series with constant term `0`.
-- source:
--   TypeDensity/Reciprocity/Plethysm.lean#L153-L161

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_b9.hex_a5.Thm_TypeDensity_constantCoeff_expSer
import Theorems.hex_52.hex_55.Thm_TypeDensity_derivative_expSer
import Theorems.hex_26.hex_82.Thm_TypeDensity_constantCoeff_logSer
import Theorems.hex_ee.hex_16.Thm_TypeDensity_mul_derivative_logSer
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
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.logSer_expSer (f : Ser) (hf : PowerSeries.constantCoeff f = 0) : logSer (expSer f) = f := by sorry
