-- Prove2me | solution 1 for GlobalTheory.RealIwasawa.dot_eq_zero_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:09.907973+00:00
-- url     : https://prove2.me/submissions/e5956a0c-b180-4500-bf51-ee724995ee1b

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}
namespace GlobalTheory.RealIwasawa
theorem _root_.solution {W : Submodule ℂ (Fin n → ℂ)} {P : Matrix (Fin n) (Fin n) ℂ} (h0 : Pᴴ = P)
    (h2 : ∀ y ∈ W, P *ᵥ y = y) {z : Fin n → ℂ} (hz : P *ᵥ z = 0) : ∀ x ∈ W, star x ⬝ᵥ z = 0 := fun x hx => by
  rw [← h2 x hx, Matrix.star_mulVec, h0, ← Matrix.dotProduct_mulVec, hz, dotProduct_zero]
end GlobalTheory.RealIwasawa
