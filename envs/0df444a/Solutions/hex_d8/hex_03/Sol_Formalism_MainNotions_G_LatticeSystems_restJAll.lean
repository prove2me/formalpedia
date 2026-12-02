-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.restJAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:18:28.129481+00:00
-- url     : https://prove2.me/submissions/e1a7dff6-232a-4547-b5cb-135299f9a173

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_8e.hex_75.Thm_Formalism_MainNotions_G_LatticeSystems_jDelta
import Theorems.hex_ae.hex_f5.Thm_Formalism_MainNotions_G_LatticeSystems_jEquiv
import Theorems.hex_c8.hex_dd.Thm_Formalism_MainNotions_G_LatticeSystems_jStep1
import Theorems.hex_91.hex_5e.Thm_Formalism_MainNotions_G_LatticeSystems_jSmith
import Theorems.hex_c7.hex_9a.Thm_Formalism_MainNotions_G_LatticeSystems_jLocal
import Theorems.hex_86.hex_71.Thm_Formalism_MainNotions_G_LatticeSystems_jBase
import Theorems.hex_b3.hex_b6.Thm_Formalism_MainNotions_G_LatticeSystems_jRank
import Theorems.hex_26.hex_40.Thm_Formalism_MainNotions_G_LatticeSystems_restJAll_of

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
theorem _root_.solution (G : GAtP p) : RestJAll G :=
  restJAll_of G (jEquiv G) (jDelta G) (fun v0 h2 hD => jRank G v0 h2 (jEquiv G) hD)
    (fun t B Dd cStar κ hB hD h1 hLP =>
      jLocal G t B Dd cStar κ hB (hLP hB.choose hB.choose_spec).1 hD
        (jStep1 G h1 (jEquiv G) hD t B (Dd + 1))
        (fun v hv => jSmith G v (t v) Dd cStar (κ v) (hLP v hv)) (jBase G))
end Formalism.MainNotions.G.LatticeSystems
