-- Prove2me | solution 1 for PositivityTheory.LocInh.tie_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:47.339584+00:00
-- url     : https://prove2.me/submissions/0aab9ac6-431b-4ca7-9edd-79625780b6c9

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Theorems.hex_8f.hex_14.Thm_P2M_PositivityTheory_LocInh__B_algebraMap_364755c662a4
import Theorems.hex_d6.hex_a5.Thm_P2M_PositivityTheory_LocInh_tie___2a8a171c8d81
import Theorems.hex_f4.hex_30.Thm_PositivityTheory_LocInh_tie_o
import Theorems.hex_79.hex_b1.Thm_P2M_PositivityTheory_LocInh__CD_uB_4220527536fc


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
theorem _root_.solution (c : ↥(MaximalUnramifiedExtension l)) : T.eB (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B c) = uB l c :=
  ιCD_injective (by rw [← tie_ι, ιB_algebraMap, tie_o, ιCD_uB])
end PositivityTheory.LocInh
