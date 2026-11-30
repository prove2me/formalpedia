-- Prove2me | solution 1 for Formalism.MainNotions.FamP.parT_cTO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:37.130312+00:00
-- url     : https://prove2.me/submissions/47c0b165-9808-4230-b3f5-54b65cf8283a

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
open Formalism.MainNotions.FamP
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.FamP
theorem _root_.solution (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) : (Fm.parT x hx i).cTO = Fm.cTO := by
  unfold cTO; rw [← Fm.parT_K x hx i]; rfl
end Formalism.MainNotions.FamP
