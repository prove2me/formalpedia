-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.open_part_of_edge_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:42.409055+00:00
-- url     : https://prove2.me/submissions/4d06b7b1-7293-4bfa-a428-d14b38ac4ff4

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_9f.hex_8f.Thm_Formalism_MainNotions_G_LatticeSystems_la_locD_of_edge
import Theorems.hex_b0.hex_f2.Thm_Formalism_MainNotions_G_LatticeSystems_open_part_of_local_and_lemma_J

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (hE : ∀ v, RestLocEdge G v) (hJ : RestJAll G) : RemainingCountingStatement G :=
  open_part_of_local_and_lemma_J G (fun v => la_locD_of_edge G v (hE v)) hJ
end Formalism.MainNotions.G.LatticeSystems
