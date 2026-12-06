-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__CD_tB_549cd69d6103
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:51:11.775778+00:00
-- url     : https://prove2.me/submissions/d475ccec-299b-40ed-a37b-80c418b8c8b9

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius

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
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution : ιCD l (tB l) = algebraMap (Per6.BdRp l) (Per6.BdR l) (tBdR l) :=
  (ιCD_cB (Per6.tA l)).trans (cD_tA l)
end PositivityTheory.LocInh
