-- Prove2me | solution 1 for Formalism.MainNotions.J.family_served_orbit_counts_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:12:52.827733+00:00
-- url     : https://prove2.me/submissions/d58435b9-013c-4090-b35e-238573a3e873

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Theorems.hex_18.hex_97.Thm_Formalism_MainNotions_J_served_orbit_counts_agree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.J
theorem _root_.solution : Formalism.MainNotions.LocalQuadraticParts.BaseIndependenceFamily Fm := fun x hx => served_orbit_counts_agree Fm x hx
end Formalism.MainNotions.J
