-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Ev.admissible_family_of_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:19.93627+00:00
-- url     : https://prove2.me/submissions/8be507e8-2657-4842-bedc-b9de42742c44

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.DIV
namespace Ev
theorem _root_.solution {P : ∀ x, Fm.x1 < x → Fm.Ix x → Prop} (h : ∀ x hx i, P x hx i) : Ev Fm P := by
  unfold Ev
  exact ⟨0, fun x _ hx i => h x hx i⟩
end Ev
end Formalism.MainNotions.DIV
