-- Prove2me | solution 1 for GlobalTheory.T.exists_coords_range_idempotent_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:21.709796+00:00
-- url     : https://prove2.me/submissions/33e3e980-b138-4a38-938f-a46054a569ac

import Mathlib
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsRangeIdempotentOfRetract
import Mathlib
import Definitions.hex_9d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsRangeIdempotentOfRetractStatement
import Theorems.hex_d6.hex_d2.Thm_GlobalTheory_idem_retract_coords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {C : Type} [CommRing C] [IsLocalRing C] (I : Ideal C), I ≠ ⊤ →
  ∀ {W : Type u} [AddCommGroup W] [Module C W] (m : ℕ) (s : W →ₗ[C] (Fin m → C ⧸ I))
  (r : (Fin m → C ⧸ I) →ₗ[C] W), r ∘ₗ s = LinearMap.id →
  ∀ (p : Module.End C W), p * p = p →
  ∃ (n : ℕ) (b : Fin n → W) (f : Fin n → W →ₗ[C] C ⧸ I),
    (∀ k, b k ∈ LinearMap.range p) ∧ (∀ k w, f k (p w) = f k w) ∧
    (∀ j k, f j (b k) = if j = k then 1 else 0) ∧
    (∀ w ∈ LinearMap.range p, (∀ k, f k w = 0) → w = 0) := by
  first | exact @GlobalTheory.idem_retract_coords | exact GlobalTheory.idem_retract_coords | (intros; apply GlobalTheory.idem_retract_coords <;> assumption)
end _root_.GlobalTheory.T
