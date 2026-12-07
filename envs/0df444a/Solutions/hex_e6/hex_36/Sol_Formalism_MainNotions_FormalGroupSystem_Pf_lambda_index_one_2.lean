-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.lambda_index_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:10:04.100654+00:00
-- url     : https://prove2.me/submissions/6577a116-2aa4-4752-80bf-01b44b9f5dce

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
theorem solution (s : Fin (G.P.n' v)) (hm : 2 ≤ G.P.m) : lamI (G.P.lam0 v) s 1 = G.P.lam0 v s ⟨0, by omega⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
