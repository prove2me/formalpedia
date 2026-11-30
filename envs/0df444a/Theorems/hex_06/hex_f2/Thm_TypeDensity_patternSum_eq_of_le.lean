-- Prove2me | Theorems.hex_06.hex_f2.Thm_TypeDensity_patternSum_eq_of_le
-- name    : TypeDensity.patternSum_eq_of_le
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:44:17.80298+00:00
-- url     : https://prove2.me/theorems/06f265b4-7f7e-4443-a348-d92ba70d16d4
-- title:
--   The pattern sum of weight `w` is independent of the ambient dimension, as long as it is at least `w`.
-- statement:
--   The pattern sum of weight `w` is independent of the ambient dimension, as long as it is at least `w`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L145-L150

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_0b.hex_90.Thm_TypeDensity_pattern_entry_le_patternWeight
import Theorems.hex_4f.hex_bc.Thm_TypeDensity_pattern_entry_eq_zero_of_lt
import Theorems.hex_76.hex_17.Thm_TypeDensity_rational_divisorCount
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

theorem TypeDensity.patternSum_eq_of_le (ε : ℤ) (a N N' w : ℕ) (hN : w ≤ N) (hN' : w ≤ N') :
    patternSum ε a N w = patternSum ε a N' w := by sorry
