-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.commute_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:43:09.992736+00:00
-- url     : https://prove2.me/submissions/c06fd98c-2bd3-4e6a-a972-b6d9bcc3c5db

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_98.hex_ff.Thm_P2M_GlobalTheory_LeviCut_GridProof_commute_proj__6bc83620ee68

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
theorem _root_.solution {A : Type} [Ring A] [Algebra ℚ A] {f X Y : A} (hX : Commute f X) (hY : Commute f Y) (K j : ℕ) :
    Commute f (proj K j X Y) :=
  commute_proj' (fun k => (hY.pow_right k).mul_right (hX.pow_right k)) K j
end GlobalTheory.LeviCut.GridProof
