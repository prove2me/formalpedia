-- Prove2me | solution 1 for PositivityTheory.ThKCT.SchI.J_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:47.945866+00:00
-- url     : https://prove2.me/submissions/9cc491e5-c9b9-4115-bb28-4ca45f2e70b3

import Mathlib
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_8d.hex_fc.Def_Development_WeilBound_ThetaLifts_SmallCones_SchInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open PositivityTheory.ThKCT.SchI
open scoped ContDiff NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.ThKCT.SchI
theorem _root_.solution (k j : ℕ) (f : SchwartzMap V ℂ) : J k j f = jet k j f := rfl
end PositivityTheory.ThKCT.SchI
