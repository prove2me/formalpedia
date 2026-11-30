-- Prove2me | Theorems.hex_06.hex_20.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_C_mem_A
-- name    : PositivityTheory.CompleteLocalMinorRing.Minor.C_mem_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:32:26.146595+00:00
-- url     : https://prove2.me/theorems/062024f6-2ee5-44fd-a411-44c2fd236993
-- title:
--   Minor: C mem A
-- statement:
--   The Minor construction uses the C mem A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L125-L128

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
variable (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]

theorem PositivityTheory.CompleteLocalMinorRing.Minor.C_mem_A {c : K} (hc : ‖c‖ ≤ 1) : (C c : K⟦X⟧) ∈ A O K := by sorry
