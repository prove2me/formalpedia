-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Q_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:36:21.68188+00:00
-- url     : https://prove2.me/submissions/2cd7afe8-75ba-41d9-bff7-feca1bcbb6b5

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
namespace GlobalTheory.SymSqForm
theorem _root_.solution (a : ℂ) (x y : Fin n → ℂ) : Q (a • x) y = a • Q x y := by
  unfold Q; rw [smul_vecMulVec, vecMulVec_smul, smul_add]
end GlobalTheory.SymSqForm
