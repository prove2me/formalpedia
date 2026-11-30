-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vEqK.ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:41:49.868265+00:00
-- url     : https://prove2.me/submissions/34cd40b3-c129-430e-8694-a232d8d7898b

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_50.hex_42.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
namespace vEqK
theorem _root_.solution {x : X.G.Kf} {g : ℝ} (h : X.vEqK x g) : x ≠ 0 := by
  rintro rfl
  have h' := h
  unfold Sys.vEqK at h'
  exact h'.2 (g + 1) (by linarith) (vGeK_zero X _)
end vEqK
end Formalism.MainNotions.FormalGroupSystem.Pf
