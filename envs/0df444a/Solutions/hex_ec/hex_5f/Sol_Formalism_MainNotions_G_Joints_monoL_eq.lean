-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.monoL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:37:03.02999+00:00
-- url     : https://prove2.me/submissions/0272f47d-c3b8-4edb-83ef-b07ee065525a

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
theorem _root_.solution {K : Type*} [Field K] {r : ℕ} (e : Fin r → ℕ) :
    monoL (K := K) e = monomial (atLetter () e) 1 := by
  unfold monoL atLetter
  rw [monomial_sum_one]
  exact Finset.prod_congr rfl fun a _ => X_pow_eq_monomial
end Formalism.MainNotions.G.Joints
