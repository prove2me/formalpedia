-- Prove2me | Theorems.hex_2b.hex_da.Thm_TypeDensity_affine_type_event_primitive_density
-- name    : TypeDensity.affine_type_event_primitive_density
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T17:39:55.815214+00:00
-- url     : https://prove2.me/theorems/2bdadc3e-f827-4d9f-b09f-14db23c9fa52
-- title:
--   **Primitive density.** Assuming the root cell law, the relative density of the affine type event `σ` among primitive coefficient vectors is `densityValue (projectiveExpr n σ) q`.
-- statement:
--   **Primitive density.** Assuming the root cell law, the relative density of the affine type event `σ` among primitive coefficient vectors is `densityValue (projectiveExpr n σ) q`.
-- source:
--   TypeDensity/Assembly/MonicCells.lean#L1254-L1340

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_a3.hex_f0.Def_TypeDensity_Blowup_Directions
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_2e.hex_89.Def_TypeDensity_Surfaces_Lengths
import Definitions.hex_99.hex_37.Def_TypeDensity_Surfaces_PowerSeries
import Definitions.hex_7d.hex_86.Def_TypeDensity_Formula_FiniteFieldCounts
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_5f.hex_81.Def_TypeDensity_Formula_PatternCounts
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_a1.hex_80.Def_TypeDensity_Blowup_Charts
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Definitions.hex_e3.hex_d6.Def_TypeDensity_Surfaces_TruncatedSeries
import Definitions.hex_bf.hex_cd.Def_TypeDensity_Blowup_TwoChartCurveData
import Definitions.hex_f1.hex_8e.Def_TypeDensity_Surfaces_ConcreteAtlas
import Definitions.hex_aa.hex_70.Def_TypeDensity_Recursion_Members
import Definitions.hex_00.hex_f2.Def_TypeDensity_Measure_MemberCharts
import Definitions.hex_f9.hex_e7.Def_TypeDensity_Recursion_Termination
import Definitions.hex_bb.hex_a6.Def_TypeDensity_Recursion_OrderDefect
import Definitions.hex_55.hex_6a.Def_TypeDensity_Assembly_NullBridges
import Definitions.hex_53.hex_76.Def_TypeDensity_Assembly_TypeEvents
import Definitions.hex_cd.hex_b5.Def_TypeDensity_Assembly_MonicCells
import Theorems.hex_9e.hex_60.Thm_TypeDensity_projective_divisor_count
import Theorems.hex_71.hex_0b.Thm_TypeDensity_projective_cells_partition
import Theorems.hex_19.hex_7f.Thm_TypeDensity_projective_cell_affine_type_event
import Theorems.hex_23.hex_72.Thm_TypeDensity_divisor_array_exists_unique
import Theorems.hex_e0.hex_23.Thm_TypeDensity_divisor_vector_properties
import Theorems.hex_1e.hex_a9.Thm_TypeDensity_finite_field_card_primePower
import Theorems.hex_8d.hex_87.Thm_TypeDensity_law_coeff_flatMap
import Theorems.hex_e5.hex_8c.Thm_TypeDensity_law_coeff_scale
import Theorems.hex_47.hex_53.Thm_TypeDensity_law_coeff_nonneg_closure
import Theorems.hex_3f.hex_59.Thm_TypeDensity_state_law_coeff_nonneg
import Theorems.hex_60.hex_87.Thm_TypeDensity_projective_cell_conditional_density
import Theorems.hex_7d.hex_89.Thm_TypeDensity_projective_normalizer_eval
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PicardGroup
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Algebra.Group.NatPowAssoc
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.affine_type_event_primitive_density (hroot : RootCellLaw) (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [Finite (IsLocalRing.ResidueField O)] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] [T2Space O] [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    (htop : IsAdic (IsLocalRing.maximalIdeal O)) (n : ℕ) (σ : FactorType) :
    MeasurableSet (affineTypeEvent O n σ ∩ {a : Fin (n+1) → O | primitive O a}) ∧
      coefficientMeasure O (n+1) (affineTypeEvent O n σ ∩ {a : Fin (n+1) → O | primitive O a}) /
      coefficientMeasure O (n+1) {a : Fin (n+1) → O | primitive O a} = densityValue
      (projectiveExpr n σ) (Nat.card (IsLocalRing.ResidueField O)) := by sorry
