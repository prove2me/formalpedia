-- Prove2me | solution 1 for DeRhamTwist.Twist.continuous_cyclotomic_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:57:29.537917+00:00
-- url     : https://prove2.me/submissions/9b10f57a-25a8-4e84-9a6b-9baa38c8e63b

import Definitions.hex_db.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
import Definitions.hex_47.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamTwists_ContinuousCyclotomicCharacter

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
theorem _root_.solution : Continuous (chi0 l) :=
  cyclotomicCharacter.continuous l ℚ_[l] (PadicAlgCl l)
end DeRhamTwist.Twist
