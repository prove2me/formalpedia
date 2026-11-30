-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.HomD.sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:35:50.653421+00:00
-- url     : https://prove2.me/submissions/0ae7dbfd-b78c-4d23-b832-091ab4b43cc4

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_85.hex_77.Thm_Formalism_MainNotions_G_Joints_HomD_neg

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
variable {R : Type*} [CommRing R] {N n : ℕ} {de : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin n) R}
namespace Formalism.MainNotions.G.Joints
namespace HomD
theorem _root_.solution (k : ℕ) (hF : HomD de F) : HomD de ((-1) ^ k * F) := by
  rcases neg_one_pow_eq_or (MvPolynomial (Fin N × Fin n) R) k with h | h
  · rw [h, one_mul]; exact hF
  · rw [h, neg_one_mul]; exact hF.neg
end HomD
end Formalism.MainNotions.G.Joints
