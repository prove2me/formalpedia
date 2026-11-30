-- Prove2me | solution 1 for LevelStatements.Lv.blockSplit_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:58:56.12237+00:00
-- url     : https://prove2.me/submissions/a2f676f8-43e7-4fcc-a2eb-ec8fdfc54f30

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries
variable {O : Type} [CommRing O]
namespace LevelStatements.Lv
theorem _root_.solution (m : ℕ) (g h : ℕ → O) :
    powerSeriesBlockSplit m (g + h) = powerSeriesBlockSplit m g + powerSeriesBlockSplit m h := by
  funext i
  ext j
  simp [powerSeriesBlockSplit]
end LevelStatements.Lv
