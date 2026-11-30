-- Prove2me | Theorems.hex_31.hex_8a.Thm_GlobalTheory_CM_RankOne_log_norm_rt
-- name    : GlobalTheory.CM.RankOne.log_norm_rt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:35:14.436263+00:00
-- url     : https://prove2.me/theorems/318aec79-c95b-5599-97d9-79a793636175
-- title:
--   Rank One: log norm rt
-- statement:
--   The Rank One construction uses the log norm rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFractionalIdealTraceFormRankOne.lean#L130-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFractionalIdealTraceFormRankOne.lean#L130-L137

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinrankEqOfInjectiveOfSpan
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_78.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealTraceFormRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.RankOne
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]

theorem GlobalTheory.CM.RankOne.log_norm_rt (H : Host E) :
    Real.log |(Algebra.norm ℚ (H.rt : E) : ℚ)| = Module.finrank ℚ E * (Real.log H.d / 2) := by sorry
