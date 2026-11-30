-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.LGe_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:39:05.796514+00:00
-- url     : https://prove2.me/submissions/6fbc7353-8760-4e8c-b302-4f12d205129c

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
variable {B : Type*} [CommRing B]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {k : ℤ} {f g : LaurentPolynomial B} (hf : LGe k f) (hg : LGe k g) : LGe k (f + g) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_add] at he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h | h
  · exact hf e h
  · exact hg e h
end Formalism.MainNotions.G.Joints
