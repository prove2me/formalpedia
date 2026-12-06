-- Prove2me | solution 1 for PositivityTheory.LocInh.tie_fil_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:12:15.904132+00:00
-- url     : https://prove2.me/submissions/313ed529-9aa3-4ac1-8618-f0d1b7b9c0bc

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Theorems.hex_6b.hex_f8.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_mem_fil_zero_iff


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
theorem _root_.solution (K : FinExt l) (x : P.R.BdR) : x ∈ (P.PD K).Fil 0 ↔
    ∃ y : Per6.BdRp l, T.eD x = algebraMap (Per6.BdRp l) (Per6.BdR l) y :=
  (T.fil K 0 x).trans (IsPerfectoidField.mem_fil_zero_iff ℂ_[l] l)
end PositivityTheory.LocInh
