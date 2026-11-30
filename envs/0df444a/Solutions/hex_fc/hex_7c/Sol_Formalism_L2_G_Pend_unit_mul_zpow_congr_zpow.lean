-- Prove2me | solution 1 for Formalism.L2.G.Pend.unit_mul_zpow_congr_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:45.982638+00:00
-- url     : https://prove2.me/submissions/9462be25-e595-45e9-bb8c-aa9e88782a62

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_a0.hex_4d.Thm_Formalism_L2_G_Pend_unit_mul_zpow_congr_zpow_of_le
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
variable {W}
namespace Formalism.L2.G.Pend
theorem _root_.solution [IsDomain W] [IsFractionRing W Qq] {p : ℕ} (hp : Irreducible (p : W)) {n n' : ℤ} {u u' : Wˣ}
    (h : algebraMap W Qq u * (p : Qq) ^ n = algebraMap W Qq u' * (p : Qq) ^ n') : n = n' := by
  rcases le_total n n' with hle | hle
  · exact unit_mul_zpow_congr_zpow_of_le hp hle h
  · exact (unit_mul_zpow_congr_zpow_of_le hp hle h.symm).symm
end Formalism.L2.G.Pend
