-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Ev.of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:44.153343+00:00
-- url     : https://prove2.me/submissions/93fe4c2e-493a-44ca-b177-159327b3b37d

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
theorem _root_.solution {P : ∀ x, Fm.Ix x → Prop} (h : ∀ x i, P x i) : Ev Fm fun x _ i => P x i := by
  unfold Ev
  exact ⟨0, fun x _ _ i => h x i⟩
end Ev
end Formalism.MainNotions.DIV
