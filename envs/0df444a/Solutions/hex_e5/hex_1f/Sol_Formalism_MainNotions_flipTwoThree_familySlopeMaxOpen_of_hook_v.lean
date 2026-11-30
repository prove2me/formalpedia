-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.familySlopeMaxOpen_of_hook_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:49:47.382867+00:00
-- url     : https://prove2.me/submissions/dcfde418-79ff-4890-bc1d-901149ca5731

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Theorems.hex_3f.hex_1e.Thm_Formalism_MainNotions_flipTwoThree_slopeMaxOpen_of_hook_two_le_v

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (hH : HookBound) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (h : fam0 Fm fun D => 2 ≤ D.host.v ∧ SlopeMaxC D) : FamilySlopeMaxOpenPart Fm 4 := by
  obtain ⟨x0, hx0⟩ := h
  exact ⟨x0, fun x hx hx1 i => slopeMaxOpen_of_hook_two_le_v hH _ (hx0 x hx hx1 i).1 (hx0 x hx hx1 i).2⟩
end Formalism.MainNotions.flipTwoThree
