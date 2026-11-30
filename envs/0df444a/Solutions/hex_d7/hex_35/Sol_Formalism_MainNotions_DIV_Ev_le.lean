-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Ev.le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:46:18.913922+00:00
-- url     : https://prove2.me/submissions/b1e91bd7-4ad3-4938-99b1-b9dc37197ec2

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
theorem _root_.solution {P : ∀ x, Fm.Ix x → Prop} (h : Ev Fm fun x _ i => P x i) : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ i, P x i := by
  obtain ⟨a, ha⟩ := h
  exact ⟨max a (Fm.x1 + 1), fun x hx i =>
    ha x (le_trans (le_max_left _ _) hx) (by linarith [le_max_right a (Fm.x1 + 1)]) i⟩
end Ev
end Formalism.MainNotions.DIV
