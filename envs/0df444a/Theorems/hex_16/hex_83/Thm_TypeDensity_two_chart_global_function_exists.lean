-- Prove2me | Theorems.hex_16.hex_83.Thm_TypeDensity_two_chart_global_function_exists
-- name    : TypeDensity.two_chart_global_function_exists
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:32:42.496831+00:00
-- url     : https://prove2.me/theorems/1683776b-82ef-4780-a413-7db3d24d7f7c
-- title:
--   A two-chart curve datum on a complete regular local surface comes from a global function `f` whose glued level generators cut out the left and right level kernels.
-- statement:
--   A two-chart curve datum on a complete regular local surface comes from a global function `f` whose glued level generators cut out the left and right level kernels.
-- source:
--   TypeDensity/Blowup/FixedTangentCellBijection.lean#L303-L319

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_2e.hex_89.Def_TypeDensity_Surfaces_Lengths
import Definitions.hex_99.hex_37.Def_TypeDensity_Surfaces_PowerSeries
import Definitions.hex_7d.hex_86.Def_TypeDensity_Formula_FiniteFieldCounts
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_a3.hex_f0.Def_TypeDensity_Blowup_Directions
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_a1.hex_80.Def_TypeDensity_Blowup_Charts
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Definitions.hex_e3.hex_d6.Def_TypeDensity_Surfaces_TruncatedSeries
import Definitions.hex_f1.hex_8e.Def_TypeDensity_Surfaces_ConcreteAtlas
import Definitions.hex_81.hex_a9.Def_TypeDensity_Blowup_DivisorPoints
import Definitions.hex_bf.hex_cd.Def_TypeDensity_Blowup_TwoChartCurveData
import Definitions.hex_aa.hex_70.Def_TypeDensity_Recursion_Members
import Definitions.hex_00.hex_f2.Def_TypeDensity_Measure_MemberCharts
import Definitions.hex_f9.hex_e7.Def_TypeDensity_Recursion_Termination
import Theorems.hex_67.hex_5c.Thm_TypeDensity_exceptional_line_equiv_chart_exceptional
import Theorems.hex_8c.hex_24.Thm_TypeDensity_two_chart_right_data_transverse_finite
import Theorems.hex_af.hex_c2.Thm_TypeDensity_two_chart_common_multiplicity_eq
import Theorems.hex_f7.hex_67.Thm_TypeDensity_level_one_kernel_polynomial
import Theorems.hex_c2.hex_18.Thm_TypeDensity_two_chart_left_level_one_kernel_polynomial
import Theorems.hex_65.hex_2b.Thm_TypeDensity_glued_level_one_normalization
import Theorems.hex_f4.hex_72.Thm_TypeDensity_overlap_level_generator_regular
import Theorems.hex_9e.hex_b5.Thm_TypeDensity_overlap_exceptional_point_comap_maximal_right
import Theorems.hex_42.hex_22.Thm_TypeDensity_overlap_point_residue_field_equiv
import Theorems.hex_d3.hex_81.Thm_TypeDensity_two_chart_level_generators_agree_on_overlap
import Theorems.hex_01.hex_16.Thm_TypeDensity_two_chart_right_points_maximal
import Theorems.hex_68.hex_73.Thm_TypeDensity_two_chart_level_generators_exist
import Theorems.hex_9e.hex_63.Thm_TypeDensity_global_function_of_two_chart_curve_data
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
import Mathlib.Topology.Algebra.MvPolynomial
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

theorem TypeDensity.two_chart_global_function_exists (R : Type) [CommRing R] (t x : R) (beta : BlowupRestriction
    R t x) (D : TwoChartCurveData R t x beta) [(Ideal.span ({t,x} : Set R)).IsMaximal]
    [IsLocalRing R] [IsNoetherianRing (BlowupChart R t x)] [IsNoetherianRing (BlowupChart R x t)]
    [IsAdicComplete (Ideal.span {t,x}) R] (hreg : RegularParameterPair R t x)
    (hregSwap : RegularParameterPair R x t) :
    ∃ f : R, ∃ G : GluedGenerators R t x beta (curveDataDegree D),
        (∀ j : ℕ, surfaceToCechInput R t x j f = (cechInputLattice R t x j).mkQ (gluedFunctionPair R
        t x G j)) ∧ ∀ j : ℕ, Ideal.span {Ideal.Quotient.mk ((chartExceptional R t x)^j) (G.left j)}
        = leftLevelKernel D j ∧
        Ideal.span {Ideal.Quotient.mk ((chartExceptional R x t)^j) (G.right j)} = rightLevelKernel D
        j := by sorry
