-- Prove2me | solution 1 for GlobalTheory.MirTower.blkU_mem_mirU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:48:42.318879+00:00
-- url     : https://prove2.me/submissions/53e3669d-400c-4c31-953b-03118739aeb1

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Theorems.hex_0c.hex_43.Thm_GlobalTheory_MirTower_blkU_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.MirTower
theorem _root_.solution (m : ℕ) {n : ℕ} (y : UnipotentBlockColumnIndex a n n → R) : blkU y ∈ mirU R a m := fun i k _ hk => by
  have : (k : ℕ) ≤ i := hk
  rw [blkU_apply, dif_neg (by omega), add_zero]
end GlobalTheory.MirTower
