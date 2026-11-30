-- Prove2me | solution 1 for Formalism.L2.G.witt_mem_integers_Cp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:41:03.082074+00:00
-- url     : https://prove2.me/submissions/360c99b9-fab6-4061-8eea-620931cd98bc

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_90.hex_12.Thm_Formalism_L2_G_mem_Oc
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
namespace Formalism.L2.G
theorem _root_.solution (x : WW p) : algebraMap (K0 p) (Kc p) (algebraMap (WW p) (K0 p) x) ∈ Oc p := by
  rw [mem_Oc, ← IsScalarTower.algebraMap_apply]
  exact isIntegral_algebraMap
end Formalism.L2.G
