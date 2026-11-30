-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.mna_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:19:45.67827+00:00
-- url     : https://prove2.me/submissions/2cb62efc-d9db-40d4-a08d-a9e8c662cbd0

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_3f.hex_3a.Thm_Formalism_MainNotions_G_LatticeSystems_restHfin
import Theorems.hex_f3.hex_15.Thm_Formalism_MainNotions_G_LatticeSystems_mna_finite_of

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (h2 : G.FinClasses) : Module.Finite G.O G.Mna :=
  mna_finite_of G (restHfin G) h2
end Formalism.MainNotions.G.LatticeSystems
