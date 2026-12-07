-- Prove2me | Theorems.hex_23.hex_74.Thm_GlobalTheory_LogResInt_logNormIntegrablePoincare
-- name    : GlobalTheory.LogResInt.logNormIntegrablePoincare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:00:18.939632+00:00
-- url     : https://prove2.me/theorems/23747fd7-d408-5d62-851f-3de4443104fb
-- title:
--   Log Res Int: log Norm Integrable Poincare
-- statement:
--   The Log Res Int construction uses the log Norm Integrable Poincare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormIntegrablePoincare.lean#L14-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormIntegrablePoincare.lean#L14-L51

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Definitions.hex_d5.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LogResolutionProjectiveLine_09840aae280abe50
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
import Definitions.hex_43.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionBoundStatement
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDropOfAnalyticSetDimension
import Definitions.hex_d3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormIntegrablePoincare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogResInt
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ENNReal

theorem GlobalTheory.LogResInt.logNormIntegrablePoincare (hR : GlobalTheory.Published.AnalyticLogResolution)
    (hD : GlobalTheory.Published.AnalyticSetDimension) : LogNormIntegrablePoincare := by sorry
