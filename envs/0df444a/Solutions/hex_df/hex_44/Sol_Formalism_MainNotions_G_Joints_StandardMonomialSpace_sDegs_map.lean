-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:33:06.712257+00:00
-- url     : https://prove2.me/submissions/741ba483-cea7-4f25-81a1-844fdc2f9b84

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_7b.hex_ed.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lMap_injective
import Theorems.hex_62.hex_71.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lMap_support
import Theorems.hex_68.hex_25.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_twistSub_map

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
variable {R R' : Type} [CommRing R] [CommRing R']
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [IsDomain R'] (f : R →+* R') (hf : Function.Injective f) {ι : Type} {n : ℕ} (LL : Letters ι)
    (S : Set ι) (j : Fin n) (A : MvPolynomial (ι × Fin n) R) :
    sDegs LL S j (MvPolynomial.map f A) = sDegs LL S j A := by
  unfold sDegs
  rw [twistSub_map, support_map_of_injective _ (lMap_injective f hf n)]
  refine Finset.biUnion_congr rfl fun m _ => ?_
  rw [coeff_map, lMap_support f hf]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
