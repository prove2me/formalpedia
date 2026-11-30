-- Prove2me | Theorems.hex_39.hex_a1.Thm_TypeDensity_frobenius_fixed_ring
-- name    : TypeDensity.frobenius_fixed_ring
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:52:41.396209+00:00
-- url     : https://prove2.me/theorems/39a12523-0b61-4f74-bf7c-f30057bba31a
-- title:
--   The elements of `O[X]/(Φ)` fixed by the Frobenius are exactly the elements of `O`.
-- statement:
--   The elements of `O[X]/(Φ)` fixed by the Frobenius are exactly the elements of `O`.
-- source:
--   TypeDensity/Unramified/FrobeniusDescent.lean#L511-L539

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Theorems.hex_58.hex_e7.Thm_TypeDensity_base_ideal_pure
import Theorems.hex_f1.hex_56.Thm_TypeDensity_finite_field_frobenius_fixed_points
import Theorems.hex_31.hex_f7.Thm_TypeDensity_unramified_adic_complete
import Theorems.hex_95.hex_03.Thm_TypeDensity_frobenius_residue_action
import Theorems.hex_ac.hex_4f.Thm_TypeDensity_residue_extension_field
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
import Mathlib.RingTheory.Henselian
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.NumberTheory.Padics.RingHoms
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.frobenius_fixed_ring (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    (Φ : Polynomial O) (hΦ : IsUnramifiedLift O Φ) (a : AdjoinRoot Φ)
    (ha : unramifiedFrobenius O Φ a = a) :
    ∃ c : O, algebraMap O (AdjoinRoot Φ) c = a := by sorry
