-- Prove2me | Theorems.hex_40.hex_1b.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerProjectiveJLineToSpecZ_chart
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerProjectiveJLineToSpecZ_chart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T03:02:03.256911+00:00
-- url     : https://prove2.me/theorems/401b16be-bf9a-409a-8159-9b2ad73e740c
-- title:
--   Tanner Lifted Product: lps Original Integer Projective JLine To Spec Z chart
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Integer Projective JLine To Spec Z chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerProperModel.lean#L879-L883
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerProperModel.lean#L879-L883

import Definitions.hex_eb.hex_a1.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModelCharts
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.OpenImmersion
import Definitions.hex_fc.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerProperModel
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped UpperHalfPlane MatrixGroups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerProjectiveJLineToSpecZ_chart (b : Bool) :
    lpsOriginalIntegerProjectiveJChartMap b ≫
      lpsOriginalIntegerProjectiveJLineToSpecZ =
    lpsOriginalIntegerProjectiveJChartToSpecZ := by sorry
