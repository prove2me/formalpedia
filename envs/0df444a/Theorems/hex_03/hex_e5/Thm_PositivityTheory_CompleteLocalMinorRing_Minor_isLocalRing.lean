-- Prove2me | Theorems.hex_03.hex_e5.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_isLocalRing
-- name    : PositivityTheory.CompleteLocalMinorRing.Minor.isLocalRing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:20.606661+00:00
-- url     : https://prove2.me/theorems/03e57210-b138-41bb-a151-24add2fb2eb0
-- title:
--   Minor: is Local Ring
-- statement:
--   The Minor construction uses the is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L44-L54

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable (O K)
include K

theorem PositivityTheory.CompleteLocalMinorRing.Minor.isLocalRing : IsLocalRing O := by sorry
