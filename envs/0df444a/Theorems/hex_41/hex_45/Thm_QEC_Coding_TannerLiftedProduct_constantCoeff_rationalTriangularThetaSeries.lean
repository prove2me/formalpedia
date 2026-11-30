-- Prove2me | Theorems.hex_41.hex_45.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalTriangularThetaSeries
-- name    : QEC.Coding.TannerLiftedProduct.constantCoeff_rationalTriangularThetaSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T21:52:03.984938+00:00
-- url     : https://prove2.me/theorems/41454c35-3c63-49c3-a468-c0edaaa6893b
-- title:
--   Tanner Lifted Product: constant Coeff rational Triangular Theta Series
-- statement:
--   The Tanner Lifted Product construction uses the constant Coeff rational Triangular Theta Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiThetaSeries.lean#L78-L81
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiThetaSeries.lean#L78-L81

import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
import Definitions.hex_03.hex_9e.Def_QEC_Coding_ExpanderCodes_JacobiThetaSeries
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Finset PowerSeries

theorem QEC.Coding.TannerLiftedProduct.constantCoeff_rationalTriangularThetaSeries :
    PowerSeries.constantCoeff rationalTriangularThetaSeries = 1 := by sorry
