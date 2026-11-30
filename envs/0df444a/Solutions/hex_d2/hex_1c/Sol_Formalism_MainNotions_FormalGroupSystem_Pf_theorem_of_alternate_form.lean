-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.theorem_of_alternate_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:39:24.27707+00:00
-- url     : https://prove2.me/submissions/55d0b5d0-f431-417a-a0e2-1a59479adf03

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_c2.hex_6e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_mHat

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : KernelCommutationUpToUnits D X) : Conclusion4 D X := by
  intro v
  obtain ⟨u, m, hu, hm, H⟩ := h v
  exact ⟨u, mHat u m, hu, vEqK_mHat X v u m hu hm, fun j hj => (H j hj).2⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
