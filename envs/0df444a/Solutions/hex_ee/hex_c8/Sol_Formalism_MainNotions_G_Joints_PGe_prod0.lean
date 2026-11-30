-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PGe_prod0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:30:23.409226+00:00
-- url     : https://prove2.me/submissions/6e537c8f-43f0-47f3-bdc4-fececb509fd8

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_ed.hex_2a.Thm_Formalism_MainNotions_G_Joints_PGe_one
import Theorems.hex_d2.hex_8e.Thm_Formalism_MainNotions_G_Joints_laurent_order_nonneg_mul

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
variable {σ : Type*}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {α : Type*} (s : Finset α) (f : α → MvPolynomial σ (LaurentPolynomial B))
    (h : ∀ i ∈ s, PGe 0 (f i)) : PGe 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction f (PGe 0) (fun _ _ => laurent_order_nonneg_mul) PGe_one h
end Formalism.MainNotions.G.Joints
