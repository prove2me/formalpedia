-- Prove2me | solution 1 for LevelStatements.Lv.blockSum_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:38:30.285993+00:00
-- url     : https://prove2.me/submissions/227382ad-95e0-4ec2-8ddc-892cbc84f978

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
theorem _root_.solution (ι : PowerSeries O →ₐ[O] PowerSeries O) (m : ℕ) (b b' : Fin m → PowerSeries O) :
    powerSeriesBlockSum ι m (b - b') = powerSeriesBlockSum ι m b - powerSeriesBlockSum ι m b' := by
  simp only [powerSeriesBlockSum, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
end LevelStatements.Lv
