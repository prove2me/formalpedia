-- Prove2me | solution 1 for Formalism.L2.G.Pend.OcC_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:34.860519+00:00
-- url     : https://prove2.me/submissions/91317e95-19b3-4d37-bfff-f104973623ab

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_09.hex_b3.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittEmbeddingsCompatible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution (x : ℂ_[p]) : x ∈ OcC p ∨ x⁻¹ ∈ OcC p := by
  rcases le_total ‖x‖ 1 with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    show ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h
end Formalism.L2.G.Pend
