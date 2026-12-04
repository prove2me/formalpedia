-- Prove2me | Theorems.hex_21.hex_19.Thm_PositivityTheory_ThKEst_Sq_sum_ext
-- name    : PositivityTheory.ThKEst.Sq.sum_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:12:34.549486+00:00
-- url     : https://prove2.me/theorems/21196845-5d2e-5d32-bbda-368ada453f7b
-- title:
--   Sq: sum ext
-- statement:
--   The Sq construction uses the sum ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L30-L34

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_d5.hex_f6.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_ConeExp
import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open scoped ENNReal
open MeasureTheory Finset PositivityTheory.ThKEst

theorem PositivityTheory.ThKEst.Sq.sum_ext {y N : ℕ} (hN : y ≤ N) (t : Fin y → ℝ) (g : ℕ → ℝ → ℝ) (hg : ∀ j, g j 0 = 0) :
    ∑ j : Fin y, g j (t j) = ∑ j ∈ range N, g j (ext t j) := by sorry
