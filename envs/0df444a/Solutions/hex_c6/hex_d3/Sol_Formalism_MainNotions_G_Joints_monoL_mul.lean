-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.monoL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:10.252831+00:00
-- url     : https://prove2.me/submissions/5dbe39d8-9f5b-4e9c-ae87-f1d707ddde9b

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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {K : Type*} [Field K] {r : ℕ} (e e' : Fin r → ℕ) :
    monoL (K := K) e * monoL e' = monoL fun a => e a + e' a := by
  unfold monoL
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => (pow_add _ _ _).symm
end Formalism.MainNotions.G.Joints
