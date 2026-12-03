-- Prove2me | solution 1 for Formalism.L2.G.Pend.aw_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:35:35.888938+00:00
-- url     : https://prove2.me/submissions/e0fc308c-f60b-4112-9359-c7932d05c3d5

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Theorems.hex_3b.hex_8a.Thm_Formalism_L2_G_Pend_update_eq_update_iff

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (j : ℕ) (La Ma : X.Lt j) (La' Ma' : X.Lt (j + 1)) :
    aw X v j La La' = aw X v j Ma Ma' ↔
      (La.1 = Ma.1 ∧ ∀ u, u ≠ X.vJ j v → La.2 u = Ma.2 u) ∧
        (La'.1 = Ma'.1 ∧ ∀ u, u ≠ X.vJ (j + 1) v → La'.2 u = Ma'.2 u) := by
  unfold aw
  exact Prod.ext_iff.trans (and_congr (Prod.ext_iff.trans (and_congr Iff.rfl (update_eq_update_iff _ _ _ _)))
    (Prod.ext_iff.trans (and_congr Iff.rfl (update_eq_update_iff _ _ _ _))))
end Formalism.L2.G.Pend
