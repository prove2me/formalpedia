-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittLift.resOp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:40.196923+00:00
-- url     : https://prove2.me/submissions/4de67d08-662e-48b1-89a9-903b2933b520

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Theorems.hex_aa.hex_94.Thm_GroundTheory_PAdicHodge_WittLift_resOp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] {ι : Type*} [Fintype ι]
variable {e : ℕ}
namespace GroundTheory.PAdicHodge.WittLift
theorem _root_.solution (A : Matrix ι ι (𝕎 k)) (c : k) (x : ι → k) :
    resOp A e (c • x) = c ^ p ^ e • resOp A e x := by
  rw [resOp_apply, resOp_apply, ← Matrix.mulVec_smul]
  congr 1
  funext i
  simp [mul_pow]
end GroundTheory.PAdicHodge.WittLift
