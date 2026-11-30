-- Prove2me | Theorems.hex_2c.hex_52.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerNormalRationalChart_smooth
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalRationalChart_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T11:19:28.528385+00:00
-- url     : https://prove2.me/theorems/2c524443-69f7-4e04-bdf2-9db6efc3f53b
-- title:
--   Tanner Lifted Product: lps Original Integer Normal Rational Chart smooth
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Integer Normal Rational Chart smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCharacteristicZeroSmooth.lean#L202-L256
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCharacteristicZeroSmooth.lean#L202-L256

import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Definitions.hex_4d.hex_28.Def_QEC_Coding_AlgebraicGeometry_Schemes_CharZeroCurveSmoothness
import Definitions.hex_84.hex_d4.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerFlatModel
import Definitions.hex_b2.hex_15.Def_QEC_Coding_ExpanderCodes_LPSOriginalLocalKaehlerInjective
import Definitions.hex_94.hex_e4.Def_QEC_Coding_ExpanderCodes_LPSOriginalGlobalNormalizationComparison
import Definitions.hex_0d.hex_1e.Def_QEC_Coding_ExpanderCodes_LPSOriginalCharacteristicZeroSmooth
set_option autoImplicit false
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalRationalChart_smooth
    (N : ℕ) [NeZero N] (hpos : 0 < N) (b : Bool) :
    Smooth (pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))
      (lpsOriginalIntegerNormalGluedChartMap N hpos b ≫
        lpsOriginalIntegerNormalGluedToSpecZ N hpos)) := by sorry
