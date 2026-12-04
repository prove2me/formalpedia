-- Prove2me | solution 1 for DeRhamTwist.Twist.tQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:57:25.229239+00:00
-- url     : https://prove2.me/submissions/789bd5c6-0be8-4892-a69a-237f401b1313

import Definitions.hex_db.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
import Definitions.hex_47.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamTwists_ContinuousCyclotomicCharacter
import Theorems.hex_e3.hex_e2.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DeRhamTwist DeRhamTwist.Twist
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst
variable {l : ℕ} [Fact l.Prime]
namespace DeRhamTwist.Twist
theorem _root_.solution : tQ l = algebraMap (BdRp l) (BdR l) (tBdR l) := by
  show algebraMap (BdRp l) (BdR l) (ACris.iota ℂ_[l] l (tA l)) = _
  rw [tA, ACris.iota_periodT]
  rfl
end DeRhamTwist.Twist
