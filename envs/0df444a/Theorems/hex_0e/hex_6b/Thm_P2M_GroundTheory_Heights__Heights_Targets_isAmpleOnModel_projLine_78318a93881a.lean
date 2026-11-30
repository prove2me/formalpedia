-- Prove2me | Theorems.hex_0e.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Targets_isAmpleOnModel_projLine_78318a93881a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_isAmpleOnModel_projLine_78318a93881a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:38:55.847124+00:00
-- url     : https://prove2.me/theorems/0e6be362-6a28-5410-b9ac-217999c3e43a
-- title:
--   P2 M Ground Theory Heights  Heights Targets is Ample On Model proj Line 78318a93881a: P2 M Ground Theory Heights  Heights Targets is Ample On Model proj Line 78318a93881a
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets is Ample On Model proj Line 78318a93881a construction uses the P2 M Ground Theory Heights  Heights Targets is Ample On Model proj Line 78318a93881a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsArithNakaiMoishezon.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsArithNakaiMoishezon.lean#L41-L54

import Mathlib
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_0c.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsArithNakaiMoishezon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_Targets_isAmpleOnModel_projLine_78318a93881a : IsAmpleOnModel (ι := GlobalTheory (Fin 2)) y fsLine1.a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«isAmpleOnModel_projLine» := P2M_GroundTheory_Heights__Heights_Targets_isAmpleOnModel_projLine_78318a93881a
