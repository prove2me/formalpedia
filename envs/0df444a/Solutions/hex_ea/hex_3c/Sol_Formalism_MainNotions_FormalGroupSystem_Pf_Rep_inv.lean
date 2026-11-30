-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Rep.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:06:42.573983+00:00
-- url     : https://prove2.me/submissions/130522fd-faf9-4c09-a687-473407ba1de4

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm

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
namespace Rep
theorem _root_.solution {x : X.G.Kf} {N : ℤ} (hx : Rep X x N) : Rep X x⁻¹ (-N) := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨u⁻¹, ?_⟩
  rw [mul_inv, zpow_neg, map_units_inv]
end Rep
end Formalism.MainNotions.FormalGroupSystem.Pf
