-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.commute_pair_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:19:39.768336+00:00
-- url     : https://prove2.me/submissions/623dbdcd-faff-45cc-9a23-4ba273b06b23

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_f8.hex_e0.Thm_GlobalTheory_LeviCut_GridProof_comm_pow_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution {A : Type} [Ring A] [Algebra ℚ A] {H X Y : A} {s : ℚ} (hX : H * X - X * H = s • X)
    (hY : H * Y - Y * H = (-s) • Y) (k : ℕ) : Commute H (Y ^ k * X ^ k) := by
  have h1 := comm_pow_of hX k
  have h2 := comm_pow_of hY k
  have e : H * (Y ^ k * X ^ k) = (H * Y ^ k - Y ^ k * H) * X ^ k + Y ^ k * (H * X ^ k - X ^ k * H)
      + Y ^ k * X ^ k * H := by noncomm_ring
  show H * (Y ^ k * X ^ k) = Y ^ k * X ^ k * H
  rw [e, h1, h2, smul_mul_assoc, mul_smul_comm, ← add_smul]
  have : ((k : ℚ) * -s + (k : ℚ) * s) = 0 := by ring
  rw [this, zero_smul, zero_add]
end GlobalTheory.LeviCut.GridProof
