-- Prove2me | solution 1 for PositivityTheory.LocInh.tie_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:41:14.503321+00:00
-- url     : https://prove2.me/submissions/7f3c66d2-03bd-417c-a378-24e76fe9cb91

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Theorems.hex_d6.hex_a5.Thm_P2M_PositivityTheory_LocInh_tie___2a8a171c8d81
import Theorems.hex_9f.hex_2d.Thm_P2M_PositivityTheory_LocInh__CD_aB_4824311965f2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied6 l P AI)
namespace PositivityTheory.LocInh
theorem _root_.solution (a : Ainf l) :
    T.eD (P.ιB (AI.ιA a)) = algebraMap (Per6.BdRp l) (Per6.BdR l) (Per6.aD l a) := by
  rw [tie_ι, T.ιA, ιCD_aB]
end PositivityTheory.LocInh
