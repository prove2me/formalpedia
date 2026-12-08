-- Prove2me | solution 2 for TypeDensity.terminal_law
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:31:08.069037+00:00
-- url     : https://prove2.me/submissions/b08400e9-bfd0-4634-b411-af6aa8ea6856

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
theorem solution (a : ℕ) :
    stateLaw (State.single a 1) = lawAtom a 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
