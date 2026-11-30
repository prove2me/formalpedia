-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:58:21.622048+00:00
-- url     : https://prove2.me/submissions/8fc22717-d445-480e-9011-d8fef814e1bb

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
namespace GlobalTheory.HermEichler
theorem _root_.solution (v w w' : Fin n → R) : hf c J v (w - w') = hf c J v w - hf c J v w' := by
  have : (fun i => c ((w - w') i)) = (fun i => c (w i)) - (fun i => c (w' i)) := by
    funext i; simp
  rw [hf, this, Matrix.mulVec_sub, dotProduct_sub]; rfl
end GlobalTheory.HermEichler
