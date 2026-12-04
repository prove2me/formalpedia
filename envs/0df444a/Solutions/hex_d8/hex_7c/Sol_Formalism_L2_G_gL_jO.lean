-- Prove2me | solution 1 for Formalism.L2.G.gL_jO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:03:59.892724+00:00
-- url     : https://prove2.me/submissions/b68e5041-d7b8-44c9-8d1c-e4d38fd202b6

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_c9.hex_af.Thm_Formalism_L2_G_intermediate_map_witt_quadratic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable (n : ℕ)
variable {p n}
namespace Formalism.L2.G
theorem _root_.solution (L : IntermediateField (KO p n) (Om p n)) (a : WQ p n) :
    gL L (algebraMap (OO p n) L (jO p n a)) =
      algebraMap (K0 p) (Kc p) (algebraMap (WW p) (K0 p) (gWW p n (jW p n a))) := by
  rw [jO, RingHom.comp_apply]
  exact intermediate_map_witt_quadratic L (jW p n a)
end Formalism.L2.G
