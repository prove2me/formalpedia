-- Prove2me | solution 1 for Formalism.L2.G.Pend.len_other
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:48:25.185651+00:00
-- url     : https://prove2.me/submissions/cd77d02f-da22-4ce9-91fa-851bbcd6307c

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_82.hex_62.Thm_Formalism_L2_G_Pend_vB_vJ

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
theorem _root_.solution : ∀ j (v' : Fin (X.Pj j).nV) (v : X.Pl) (L : (X.Pj j).Tup)
    (L'' : Submodule ((X.Pj j).W v') (Fin ((X.Pj j).m + 1) → (X.Pj j).Qq v')),
    v ≠ X.vB j v' → len X v j (Function.update L v' L'') = len X v j L := by
  intro j v' v L L'' hv
  unfold len
  have hne : X.vJ j v ≠ v' := by
    intro h
    apply hv
    rw [← h, vB_vJ]
  have hu : Function.update L v' L'' (X.vJ j v) = L (X.vJ j v) := by
    first
    | exact Function.update_of_ne hne _ _
    | exact Function.update_noteq hne _ _
    | exact dif_neg hne
  rw [hu]
end Formalism.L2.G.Pend
