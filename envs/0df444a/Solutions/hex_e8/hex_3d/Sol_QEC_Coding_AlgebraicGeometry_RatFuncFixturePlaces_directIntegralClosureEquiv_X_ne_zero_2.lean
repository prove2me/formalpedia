-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.directIntegralClosureEquiv_X_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:01.285511+00:00
-- url     : https://prove2.me/submissions/660461c3-927f-47a4-a139-2592f006bb84

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Polynomial.Quotient
import Definitions.hex_76.hex_db.Def_QEC_Coding_AlgebraicGeometry_Places_AffineGlobalPlace
import Definitions.hex_6e.hex_2f.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlaceDegree
import Definitions.hex_69.hex_37.Def_QEC_Coding_AlgebraicGeometry_Places_InverseInfinityFibre
import Definitions.hex_4f.hex_08.Def_QEC_Coding_AlgebraicGeometry_Places_RationalIntegralClosure
import Definitions.hex_18.hex_eb.Def_QEC_Coding_AlgebraicGeometry_Places_RationalFieldPlaces
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces
open scoped Polynomial RatFunc WithZero
open RatFuncFixtureDirectIntegralClosure
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces._p2m_local_instance_59938da7a3_22
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldRationalAlgebra
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldPolynomialAlgebra
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldScalarTower
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldFunctionField
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldSeparable
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldFractionRing
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.directConstantAlgebra
theorem solution :
    directIntegralClosureEquiv Polynomial.X ≠ 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold directIntegralClosureEquiv; try unfold Polynomial.X; first | rfl | simp_all | ring | omega | grind | aesop)
