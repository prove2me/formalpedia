-- Prove2me | solution 1 for GlobalTheory.StabPair.det_one_add_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:59:16.801365+00:00
-- url     : https://prove2.me/submissions/a01db293-5fcd-444e-9ee1-49eff4961cb8

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_68.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitStabilizerDeterminantCharacter
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.StabPair
namespace GlobalTheory.StabPair
theorem _root_.solution {m : Type} [Fintype m] [DecidableEq m] {k : Type} [Field k] (a b : m → k) :
    (1 + vecMulVec a b).det = 1 + b ⬝ᵥ a := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
end GlobalTheory.StabPair
