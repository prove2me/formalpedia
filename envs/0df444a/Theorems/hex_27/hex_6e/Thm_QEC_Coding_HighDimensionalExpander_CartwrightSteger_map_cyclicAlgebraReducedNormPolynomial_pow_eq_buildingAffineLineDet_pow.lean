-- Prove2me | Theorems.hex_27.hex_6e.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_map_cyclicAlgebraReducedNormPolynomial_pow_eq_buildingAffineLineDet_pow
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.map_cyclicAlgebraReducedNormPolynomial_pow_eq_buildingAffineLineDet_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T16:22:54.253192+00:00
-- url     : https://prove2.me/theorems/276e0a09-e88d-4072-96e3-6bc5aee1c1b5
-- title:
--   Cartwright Steger: map cyclic Algebra Reduced Norm Polynomial pow eq building Affine Line Det pow
-- statement:
--   The Cartwright Steger construction uses the map cyclic Algebra Reduced Norm Polynomial pow eq building Affine Line Det pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Norm/IntrinsicNorm.lean#L500-L527
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Norm/IntrinsicNorm.lean#L500-L527

import Definitions.hex_96.hex_cd.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Norm_GlobalNormOneBridge
import Definitions.hex_d6.hex_85.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_SplittingFieldDescent
import Definitions.hex_1e.hex_51.Def_QEC_Coding_HighDimensionalExpander_Algebra_MatrixAlgebraNorm
import Mathlib.Algebra.Polynomial.Roots
import Definitions.hex_c3.hex_4b.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Norm_IntrinsicNorm
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped Polynomial

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.map_cyclicAlgebraReducedNormPolynomial_pow_eq_buildingAffineLineDet_pow
    (P : BasePrime) (r : Rank) (x : CyclicAlgebra P r) :
    Polynomial.map (algebraMap (FunctionField P) (BuildingLocalField P))
        (cyclicAlgebraReducedNormPolynomial P r x) ^ r.matrixRank =
      Matrix.affineLineDet (cyclicAlgebraToBuilding P r x) ^ r.matrixRank := by sorry
