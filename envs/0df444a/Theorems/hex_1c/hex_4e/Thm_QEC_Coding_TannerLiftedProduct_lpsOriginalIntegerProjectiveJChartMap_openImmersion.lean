-- Prove2me | Theorems.hex_1c.hex_4e.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerProjectiveJChartMap_openImmersion
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerProjectiveJChartMap_openImmersion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T02:55:49.527349+00:00
-- url     : https://prove2.me/theorems/1c4e37d7-8835-43a2-a978-ace41396e892
-- title:
--   Tanner Lifted Product: lps Original Integer Projective JChart Map open Immersion
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Integer Projective JChart Map open Immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerProperModel.lean#L348-L350
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerProperModel.lean#L348-L350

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

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerProjectiveJChartMap_openImmersion (b : Bool) :
    IsOpenImmersion (lpsOriginalIntegerProjectiveJChartMap b) := by sorry
