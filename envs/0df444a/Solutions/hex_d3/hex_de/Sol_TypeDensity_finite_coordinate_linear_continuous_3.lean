-- Prove2me | solution 3 for TypeDensity.finite_coordinate_linear_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:01.503431+00:00
-- url     : https://prove2.me/submissions/d5f2b923-813a-414f-99cc-c1d648f6ffbf

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.MvPolynomial
set_option autoImplicit false

open TypeDensity
open MeasureTheory
open scoped BigOperators ENNReal
theorem solution (O : Type) [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] (m n : ℕ) (L : (Fin m → O) →ₗ[O] (Fin n → O)) :
    Continuous L := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
