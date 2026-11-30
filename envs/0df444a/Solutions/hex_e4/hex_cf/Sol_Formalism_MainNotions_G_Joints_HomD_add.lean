-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.HomD.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:05:47.887775+00:00
-- url     : https://prove2.me/submissions/4f9e43f9-e844-4f4d-b840-10dbbc7b9c39

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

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
theorem _root_.solution (hF : HomD de F) (hG : HomD de G) : HomD de (F + G) := by
  intro m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  · exact hF m h
  · exact hG m h
end HomD
end Formalism.MainNotions.G.Joints
