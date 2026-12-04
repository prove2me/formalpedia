-- Prove2me | Theorems.hex_32.hex_09.Thm_PositivityTheory_ThKEst_oneVar_sep
-- name    : PositivityTheory.ThKEst.oneVar_sep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:13:26.802695+00:00
-- url     : https://prove2.me/theorems/3209205f-c21f-56d4-a146-902c128e7b46
-- title:
--   Th KEst: one Var sep
-- statement:
--   The Th KEst construction uses the one Var sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/OneVar.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/OneVar.lean#L16-L29

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_67.hex_a1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_OneVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped NNReal ENNReal
open MeasureTheory Metric
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem PositivityTheory.ThKEst.oneVar_sep (Λ : Submodule ℤ V) [DiscreteTopology Λ] :
    ∃ ε : ℝ, 0 < ε ∧ Pairwise (Function.onFun Disjoint fun x : Λ => ball (x : V) ε) := by sorry
