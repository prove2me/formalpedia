-- Prove2me | solution 1 for GlobalTheory.exists_ratMatrix_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:50:06.502918+00:00
-- url     : https://prove2.me/submissions/2f64635d-2bb1-43f0-8d4a-84caa30915e2

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]
namespace GlobalTheory
theorem _root_.solution {n : Type} (A : Matrix n n ℝ) :
    (∀ i j, ∃ q : ℚ, A i j = q) ↔ ∃ B : Matrix n n ℚ, B.map (Rat.castHom ℝ) = A := by
  constructor
  · intro h
    choose B hB using h
    exact ⟨Matrix.of B, by ext i j; simp [hB]⟩
  · rintro ⟨B, rfl⟩ i j
    exact ⟨B i j, by simp⟩
end GlobalTheory
