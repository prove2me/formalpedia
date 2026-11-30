-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:37:41.740795+00:00
-- url     : https://prove2.me/submissions/92d8bfa7-a204-46df-afe5-b7ebd23434af

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_ea.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_inv
import Theorems.hex_ba.hex_12.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_iff_of_rep
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep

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
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {x : X.G.Kf} {g : ℝ} (hx : X.vEqK x g) :
    X.vEqK x⁻¹ (-g) := by
  obtain ⟨N, hN, he, hg⟩ := vEqK.rep X hfr hx
  rw [vEqK_iff_of_rep X hfr (Rep.inv X hN)]
  refine ⟨he, ?_⟩
  push_cast
  rw [neg_mul, hg]
end Formalism.MainNotions.FormalGroupSystem.Pf
