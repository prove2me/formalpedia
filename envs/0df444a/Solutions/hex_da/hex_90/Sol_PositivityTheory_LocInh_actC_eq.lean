-- Prove2me | solution 1 for PositivityTheory.LocInh.actC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:12:19.345264+00:00
-- url     : https://prove2.me/submissions/dd599e07-e92c-453c-b3f0-17735d9d41a6

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Theorems.hex_f9.hex_66.Thm_GroundTheory_PAdicHodge_eq_galCp_of_continuous
import Theorems.hex_5f.hex_30.Thm_PositivityTheory_LocInh_actC_ext
import Theorems.hex_60.hex_5e.Thm_PositivityTheory_LocInh_actC_norm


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
namespace PositivityTheory.LocInh
theorem _root_.solution (AI : LocAinf l P) (g : GQ l) (y : ℂ_[l]) : AI.actC g y = actC l g y :=
  congrFun (eq_galCp_of_continuous (Per6.toBot g) (AI.actC g)
    (AddMonoidHomClass.isometry_of_norm (AI.actC g) (AI.actC_norm g)).continuous
    (AI.actC_ext g)) y
end PositivityTheory.LocInh
