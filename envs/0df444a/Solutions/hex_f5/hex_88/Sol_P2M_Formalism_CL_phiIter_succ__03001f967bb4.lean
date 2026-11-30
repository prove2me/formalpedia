-- Prove2me | solution 1 for P2M_Formalism_CL_phiIter_succ__03001f967bb4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:01:14.10978+00:00
-- url     : https://prove2.me/submissions/fdc55d41-0057-4e4b-870e-637404a8b268

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL
theorem _root_.solution (g : ℕ) : phiIter p (g + 1) = (phiPoly p).comp (phiIter p g) := by
  unfold phiIter; rw [Function.iterate_succ_apply']
end Formalism.CL
