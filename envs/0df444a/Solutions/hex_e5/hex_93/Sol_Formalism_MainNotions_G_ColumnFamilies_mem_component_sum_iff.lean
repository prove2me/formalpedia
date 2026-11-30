-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.mem_component_sum_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:21:16.542325+00:00
-- url     : https://prove2.me/submissions/6272ad60-3abb-4e9a-9f43-143391b19247

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Theorems.hex_0e.hex_9a.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_iSup_components_iff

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
theorem _root_.solution (i : κ) (pi : Set (Λ i)) (x : V) : x ∈ componentSum J i pi ↔ ∀ a, a ∉ pi → J.e i a x = 0 := mem_iSup_components_iff (J.sys i) pi x
end Formalism.MainNotions.G.ColumnFamilies
