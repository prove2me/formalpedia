-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PGe_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:41.026073+00:00
-- url     : https://prove2.me/submissions/d99272fe-056d-45ad-a222-d6768e2c075c

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_04.hex_35.Thm_Formalism_MainNotions_G_Joints_PGe_zero
import Theorems.hex_b3.hex_a1.Thm_Formalism_MainNotions_G_Joints_PGe_add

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
theorem _root_.solution {α : Type*} (s : Finset α) (f : α → MvPolynomial σ (LaurentPolynomial B)) (k : ℤ)
    (h : ∀ i ∈ s, PGe k (f i)) : PGe k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (PGe k) (fun _ _ => PGe_add) (PGe_zero k) h
end Formalism.MainNotions.G.Joints
