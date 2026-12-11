-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.topOdd_ne_endAny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T20:58:19.396765+00:00
-- url     : https://prove2.me/submissions/d010f93a-f4da-4a91-98b2-a2e74083c428

import Definitions.hex_3f.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultMk
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
import Theorems.hex_18.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_mem
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (X : Loc) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) (j' : Fin (numSeg X.TT)) :
    topOdd X j i ≠ topEnd X j' := by
  intro h
  have h1 : (segPos X.TT j i).val = (segNext X.TT j').val := congrArg (fun x : X.TT => (x.val : ℕ)) h
  exact (pos_mem X.TT j i).2 (h1 ▸ (next_mem X.TT j').2)
end Formalism.MainNotions.ColumnSystems.Pf
