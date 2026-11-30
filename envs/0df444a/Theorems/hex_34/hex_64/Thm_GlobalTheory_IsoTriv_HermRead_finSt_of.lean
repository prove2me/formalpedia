-- Prove2me | Theorems.hex_34.hex_64.Thm_GlobalTheory_IsoTriv_HermRead_finSt_of
-- name    : GlobalTheory.IsoTriv.HermRead.finSt_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:40.455713+00:00
-- url     : https://prove2.me/theorems/34640f91-bc49-596b-a4c1-f21ff9f10b05
-- title:
--   Herm Read: fin St of
-- statement:
--   The Herm Read construction uses the fin St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaugeHermitianCombinationOfSteps.lean#L52-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaugeHermitianCombinationOfSteps.lean#L52-L110

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_78.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugeHermitianCombinationOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.HermRead
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.TB (dAct)

theorem GlobalTheory.IsoTriv.HermRead.finSt_of (hAdd : AddSt) (hAct : ActSt) (hUnit : UnitSt) (hBi : BiaddSt) : FinSt := by sorry
