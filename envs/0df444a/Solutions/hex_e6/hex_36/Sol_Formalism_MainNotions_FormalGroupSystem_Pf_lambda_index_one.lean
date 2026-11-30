-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.lambda_index_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:08:32.272118+00:00
-- url     : https://prove2.me/submissions/ba9b483d-f74c-477b-b4d3-28024449ea4d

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
theorem _root_.solution (s : Fin (G.P.n' v)) (hm : 2 ≤ G.P.m) : lamI (G.P.lam0 v) s 1 = G.P.lam0 v s ⟨0, by omega⟩ := by
  unfold lamI; rw [dif_pos ⟨le_rfl, by omega⟩]
end Formalism.MainNotions.FormalGroupSystem.Pf
