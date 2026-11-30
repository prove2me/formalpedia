-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.nt_map_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:24:27.708766+00:00
-- url     : https://prove2.me/submissions/4b893107-2d40-487c-bb28-b63c5f0ace10

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (g : GL (Fin k) Qq) (A : Submodule W (Fin k → Qq)) :
    (A.map (nt_phi W g)).map (nt_phi W g⁻¹) = A := by
  rw [← Submodule.map_comp]
  have : (nt_phi W g⁻¹) ∘ₗ (nt_phi W g) = LinearMap.id := LinearMap.ext fun x => nt_phi_inv g x
  rw [this, Submodule.map_id]
end Formalism.MainNotions.G.LatticeSystems
