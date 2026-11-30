-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.yEnd_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:34:07.371706+00:00
-- url     : https://prove2.me/submissions/193a67d8-7aaa-454c-92a9-eb3258049acb

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_04.hex_af.Thm_Formalism_MainNotions_G_LatticeSystems_ef_yv_comm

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (u v : Fin G.P.nV) : Commute (yEnd G u) (yEnd G v) := by
  apply LinearMap.ext
  intro F
  exact funext fun i => ef_yv_comm G.P u v (F i)
end Formalism.MainNotions.G.LatticeSystems
