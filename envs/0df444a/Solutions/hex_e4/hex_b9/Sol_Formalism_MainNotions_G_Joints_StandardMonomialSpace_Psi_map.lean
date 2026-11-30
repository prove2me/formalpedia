-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.Psi_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:19:31.366912+00:00
-- url     : https://prove2.me/submissions/1b7c36df-03b5-4b1e-861b-3bd12abfe5d3

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_9a.hex_2d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lift_Kcol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {N n : ℕ}
    (mu : Fin (N + 1) → Fin n → ℤ) (I : ℤ → Finset (Fin n)) :
    MvPolynomial.map f (Psi R mu I) = Psi R' mu I := by
  unfold Psi
  rw [map_prod]
  exact Finset.prod_congr rfl fun c _ => lift_Kcol_map f mu c N (I c)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
