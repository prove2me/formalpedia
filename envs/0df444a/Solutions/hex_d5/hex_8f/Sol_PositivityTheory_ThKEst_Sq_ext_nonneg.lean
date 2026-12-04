-- Prove2me | solution 1 for PositivityTheory.ThKEst.Sq.ext_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:32:40.813318+00:00
-- url     : https://prove2.me/submissions/672d4554-7217-4d71-924b-9a9ecbd306ec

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
namespace PositivityTheory.ThKEst.Sq
theorem _root_.solution {y : ℕ} {t : Fin y → ℝ} (ht : t ∈ Cone y) (j : ℕ) : 0 ≤ ext t j := by
  unfold ext
  split_ifs
  · exact ht.2 _
  · exact le_rfl
end PositivityTheory.ThKEst.Sq
