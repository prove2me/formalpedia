-- Prove2me | solution 1 for GlobalTheory.T.left_inverse_of_integral_solutions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:37:41.61233+00:00
-- url     : https://prove2.me/submissions/6af3c090-8c7f-41e7-9022-e343a2fd290f

import Mathlib
import Definitions.hex_5c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseOfIntegralSolutions
import Mathlib
import Definitions.hex_79.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseOfIntegralSolutionsStatement
import Theorems.hex_9c.hex_1a.Thm_GlobalTheory_dvr_matrix_exists_leftInverse_of_saturated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V Fr : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field Fr] [Algebra V Fr] [IsFractionRing V Fr] (n m : ℕ) (A : Matrix (Fin n) (Fin m) V), (∀ (cf : Fin m → Fr) (b : Fin n → V), (A.map (algebraMap V Fr)).mulVec cf = (fun j => algebraMap V Fr (b j)) → ∀ i, ∃ a : V, algebraMap V Fr a = cf i) → ∃ B : Matrix (Fin m) (Fin n) V, B * A = 1 := by
  first | exact @GlobalTheory.dvr_matrix_exists_leftInverse_of_saturated | exact GlobalTheory.dvr_matrix_exists_leftInverse_of_saturated | (intros; apply GlobalTheory.dvr_matrix_exists_leftInverse_of_saturated <;> assumption)
end _root_.GlobalTheory.T
