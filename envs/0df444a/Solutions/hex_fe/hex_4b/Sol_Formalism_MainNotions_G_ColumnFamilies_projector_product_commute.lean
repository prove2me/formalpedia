-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.projector_product_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:11:42.488467+00:00
-- url     : https://prove2.me/submissions/6c7eb6f9-fd3e-4919-8b15-7d4a06c2bd2d

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Theorems.hex_78.hex_fd.Thm_Formalism_MainNotions_G_ColumnFamilies_projectors_commute
import Theorems.hex_af.hex_62.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_cons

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
theorem _root_.solution (lam : ∀ i, Λ i) (l : List κ) (j : κ) (c : Λ j) (x : V) :
    J.e j c (projectorProduct J lam l x) = projectorProduct J lam l (J.e j c x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [projector_product_cons, projector_product_cons, projectors_commute, ih]
end Formalism.MainNotions.G.ColumnFamilies
