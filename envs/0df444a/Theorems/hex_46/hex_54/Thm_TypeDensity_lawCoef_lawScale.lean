-- Prove2me | Theorems.hex_46.hex_54.Thm_TypeDensity_lawCoef_lawScale
-- name    : TypeDensity.lawCoef_lawScale
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:01:56.808323+00:00
-- url     : https://prove2.me/theorems/4654f587-e981-471b-9e91-496a1da5d101
-- title:
--   `lawCoef` turns `lawScale x` into multiplication by the scalar `x.rational`.
-- statement:
--   `lawCoef` turns `lawScale x` into multiplication by the scalar `x.rational`.
-- source:
--   TypeDensity/Reciprocity/Plethysm.lean#L771-L774

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_f7.hex_3a.Thm_TypeDensity_lawInterp_lawScale
import Theorems.hex_35.hex_86.Thm_TypeDensity_Expr_rational_mul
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

theorem TypeDensity.lawCoef_lawScale (x : Expr) (L : Law) :
    lawCoef (lawScale x L) = scalar x.rational * lawCoef L := by sorry
