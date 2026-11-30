-- Prove2me | Theorems.hex_25.hex_3e.Thm_QEC_Coding_AlgebraicGeometry_InverseAffinePlace_globalPlace_valuation
-- name    : QEC.Coding.AlgebraicGeometry.InverseAffinePlace.globalPlace_valuation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:45:49.937233+00:00
-- url     : https://prove2.me/theorems/253e88c1-5539-4c42-8379-d3a8c20ed732
-- title:
--   Inverse Affine Place: global Place valuation
-- statement:
--   The global place constructed from an inverse-chart fibre point retains
--   exactly that point's normalized affine adic valuation.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Places/InverseInfinityFibre.lean#L227-L245
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Places/InverseInfinityFibre.lean#L227-L245

import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Definitions.hex_76.hex_db.Def_QEC_Coding_AlgebraicGeometry_Places_AffineGlobalPlace
import Definitions.hex_49.hex_6a.Def_QEC_Coding_AlgebraicGeometry_Places_InverseAffinePlace
import Definitions.hex_69.hex_37.Def_QEC_Coding_AlgebraicGeometry_Places_InverseInfinityFibre
import Theorems.hex_1c.hex_30.Thm_QEC_Coding_AlgebraicGeometry_AffinePlace_globalPlace_valuation

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open QEC.Coding.AlgebraicGeometry.InverseAffinePlace
open scoped Polynomial RatFunc
variable (k F : Type*)
variable [Field k] [Finite k] [Field F]
variable [oldPolynomialAlgebra : Algebra k[X] F]
variable [oldRationalAlgebra : Algebra k⟮X⟯ F]
variable [oldScalarTower : IsScalarTower k[X] k⟮X⟯ F]
variable [oldFunctionField : _root_.FunctionField k F]
variable [oldSeparable : Algebra.IsSeparable k⟮X⟯ F]
local notation3 "inverseRationalAlgebra" =>
  transportedRationalAlgebra (k := k) (F := F)
    (oldRationalAlgebra := oldRationalAlgebra)
local notation3 "inversePolynomialAlgebra" =>
  transportedPolynomialAlgebra (k := k) (F := F)
    (oldRationalAlgebra := oldRationalAlgebra)
local notation3 "inverseScalarTower" =>
  transportedScalarTower (k := k) (F := F)
    (oldRationalAlgebra := oldRationalAlgebra)
local notation3 "inverseFunctionField" =>
  transportedFunctionField (k := k) (F := F)
    (oldRationalAlgebra := oldRationalAlgebra) (oldFunctionField := oldFunctionField)
local notation3 "inverseIsSeparable" =>
  transportedIsSeparable (k := k) (F := F)
    (oldRationalAlgebra := oldRationalAlgebra) (oldSeparable := oldSeparable)
local notation3 "inverseCarrier" =>
  carrier (k := k) (F := F)
    (oldRationalAlgebra := oldRationalAlgebra)

theorem QEC.Coding.AlgebraicGeometry.InverseAffinePlace.globalPlace_valuation (v : infinityFibre (k := k) (F := F)
    (oldRationalAlgebra := oldRationalAlgebra)) :
    letI : Algebra k⟮X⟯ F := inverseRationalAlgebra
    letI : Algebra k[X] F := inversePolynomialAlgebra
    letI : IsScalarTower k[X] k⟮X⟯ F := inverseScalarTower
    letI : _root_.FunctionField k F := inverseFunctionField
    letI : Algebra.IsSeparable k⟮X⟯ F := inverseIsSeparable
    letI : Algebra k F := AffinePlace.constantAlgebra k F
    (globalPlace (k := k) (F := F) (oldRationalAlgebra := oldRationalAlgebra)
      (oldFunctionField := oldFunctionField) (oldSeparable := oldSeparable) v).valuation =
      AffinePlace.valuation k F v.1 := by sorry
