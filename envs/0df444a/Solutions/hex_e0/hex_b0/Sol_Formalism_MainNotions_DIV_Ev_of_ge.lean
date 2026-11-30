-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Ev.of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:48:36.517085+00:00
-- url     : https://prove2.me/submissions/ea8cf474-2978-4bf4-bf42-090cf33a5e31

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
theorem _root_.solution {P : ∀ x, Fm.Ix x → Prop} (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i, P x i) : Ev Fm fun x _ i => P x i := by
  obtain ⟨a, ha⟩ := h
  unfold Ev
  exact ⟨a, fun x hx _ i => ha x hx i⟩
end Ev
end Formalism.MainNotions.DIV
