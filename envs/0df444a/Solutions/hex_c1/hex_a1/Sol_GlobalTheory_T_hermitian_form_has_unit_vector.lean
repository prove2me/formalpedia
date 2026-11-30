-- Prove2me | solution 1 for GlobalTheory.T.hermitian_form_has_unit_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:47:14.560757+00:00
-- url     : https://prove2.me/submissions/4ee55db5-39c1-4ffc-b19f-4afe5c7106be

import Mathlib
import Definitions.hex_ab.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVector
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVectorStatement
import Theorems.hex_77.hex_50.Thm_GlobalTheory_hform_exists_unit_value


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (τ : R →+* R) (H H' : Matrix n n R) (p w v : R), (∀ a, τ (τ a) = a) → w + τ w = 1 → (w - τ w) * v = 1 → Formalism.UG.cT τ H = H → H * H' = 1 → (∀ a, τ a = a → (¬ ∃ s, a = p * s) → IsUnit a) → (¬ ∃ s, p * s = 1) → ∃ e : n → R, IsUnit (Formalism.UG.hform τ H e e) := by
  first | exact @GlobalTheory.hform_exists_unit_value | exact GlobalTheory.hform_exists_unit_value | (intros; apply GlobalTheory.hform_exists_unit_value <;> assumption)
end _root_.GlobalTheory.T
