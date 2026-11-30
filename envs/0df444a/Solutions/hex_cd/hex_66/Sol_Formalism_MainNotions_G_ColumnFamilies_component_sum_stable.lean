-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.component_sum_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:33:40.860485+00:00
-- url     : https://prove2.me/submissions/ba9f6fec-98c0-445c-a55f-92da3405a971

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Theorems.hex_e5.hex_93.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_component_sum_iff
import Theorems.hex_78.hex_fd.Thm_Formalism_MainNotions_G_ColumnFamilies_projectors_commute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (i : κ) (pi : Set (Λ i)) (j : κ) (c : Λ j) (x : V) (hx : x ∈ componentSum J i pi) :
    J.e j c x ∈ componentSum J i pi := by
  rw [mem_component_sum_iff] at hx ⊢
  intro a ha
  rw [projectors_commute, hx a ha, map_zero]
end Formalism.MainNotions.G.ColumnFamilies
