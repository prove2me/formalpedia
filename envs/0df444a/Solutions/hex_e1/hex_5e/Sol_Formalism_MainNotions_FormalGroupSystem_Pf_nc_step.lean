-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nc_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:45:17.626214+00:00
-- url     : https://prove2.me/submissions/37a405d2-2bc6-486f-9d4b-9104fc9e9437

import Definitions.hex_e2.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcCGNonneg
import Definitions.hex_c5.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcTsumOdd
import Theorems.hex_1c.hex_04.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_notSg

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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {T p : ℕ} (hg : GIdx D.host T p) : Formalism.MainNotions.G.stepP D p = Formalism.MainNotions.G.hP D p := by
  unfold Formalism.MainNotions.G.stepP; rw [if_neg (nc_notSg hg)]
end Formalism.MainNotions.FormalGroupSystem.Pf
