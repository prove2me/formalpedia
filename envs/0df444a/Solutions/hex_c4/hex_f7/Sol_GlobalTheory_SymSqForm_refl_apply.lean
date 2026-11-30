-- Prove2me | solution 1 for GlobalTheory.SymSqForm.refl_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:36.893822+00:00
-- url     : https://prove2.me/submissions/eb6e7f4b-59fd-42f2-a909-306d26165362

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace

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
open GlobalTheory.SymSqForm
variable {n : ℕ}
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}
namespace GlobalTheory.SymSqForm
theorem _root_.solution (u x : Fin n → ℂ) (c : ℂ) :
    (1 - c • vecMulVec u u) *ᵥ x = x - (c * (u ⬝ᵥ x)) • u := by
  ext a
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
end GlobalTheory.SymSqForm
