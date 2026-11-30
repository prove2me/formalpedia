-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nc_w_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:52.673163+00:00
-- url     : https://prove2.me/submissions/26cb959a-588a-4a25-bedb-e13ef997e0bd

import Definitions.hex_36.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumEOf
import Definitions.hex_0b.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LambdaIndexTwo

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
variable {p : ℕ} {G : Formalism.MainNotions.G.GAtP p} (Fl : Formalism.MainNotions.G.Fills G) (v : Fin G.P.nV)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (s : Fin (G.P.n' v)) (j : ℕ) (hj : 1 ≤ j) : Fl.w v 1 s ≤ Fl.w v j s := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih => exact le_trans ih (Fl.w_mono v s l hl)
end Formalism.MainNotions.FormalGroupSystem.Pf
