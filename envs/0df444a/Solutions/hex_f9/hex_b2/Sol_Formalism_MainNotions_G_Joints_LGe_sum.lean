-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.LGe_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:55:31.476389+00:00
-- url     : https://prove2.me/submissions/eb37c145-eb21-416e-a403-852fa89a3042

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_8c.hex_8a.Thm_Formalism_MainNotions_G_Joints_LGe_zero
import Theorems.hex_d3.hex_9f.Thm_Formalism_MainNotions_G_Joints_LGe_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {B : Type*} [CommRing B]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {α : Type*} (s : Finset α) (f : α → LaurentPolynomial B) (k : ℤ) (h : ∀ i ∈ s, LGe k (f i)) :
    LGe k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (LGe k) (fun _ _ => LGe_add) (LGe_zero k) h
end Formalism.MainNotions.G.Joints
