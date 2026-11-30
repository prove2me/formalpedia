-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PGe_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:04:02.366038+00:00
-- url     : https://prove2.me/submissions/01d23361-cdc9-4ad4-982f-c3522d2914dc

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_8f.hex_a2.Thm_Formalism_MainNotions_G_Joints_LGe_mul
import Theorems.hex_f9.hex_b2.Thm_Formalism_MainNotions_G_Joints_LGe_sum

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
theorem _root_.solution {j k : ℤ} {H G : MvPolynomial σ (LaurentPolynomial B)} (hH : PGe j H) (hG : PGe k G) :
    PGe (j + k) (H * G) := by
  intro m
  rw [MvPolynomial.coeff_mul]
  exact LGe_sum _ _ _ fun x _ => LGe_mul (hH _) (hG _)
end Formalism.MainNotions.G.Joints
