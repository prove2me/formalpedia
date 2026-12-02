-- Prove2me | solution 1 for Formalism.L2.G.Pend.lenLat_colSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:37:29.234155+00:00
-- url     : https://prove2.me/submissions/c62b57aa-49e1-461c-a15f-89e70ad3c006

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_af.hex_6f.Thm_Formalism_L2_G_Pend_ordP_mul_unit
import Theorems.hex_81.hex_e3.Thm_Formalism_L2_G_Pend_det_of_colSpan_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
theorem _root_.solution [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W Qq] {p : ℕ}
    (hp : Irreducible (p : W)) {k : ℕ} (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) :
    lenLat W p (colSpan W g) = -ordP W p g.det := by
  have hL : IsLattice W (colSpan W g) := ⟨g, hg, rfl⟩
  rw [lenLat, dif_pos hL]
  obtain ⟨_, heq⟩ := hL.choose_spec
  obtain ⟨u, hu⟩ := det_of_colSpan_eq g hL.choose hg heq
  rw [hu, ordP_mul_unit hp hg.ne_zero]
end Formalism.L2.G.Pend
