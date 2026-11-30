-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittLift.red_matOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:58.475891+00:00
-- url     : https://prove2.me/submissions/334a54dc-c258-4df6-9659-dd1c3016eaef

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Theorems.hex_22.hex_d2.Thm_GroundTheory_PAdicHodge_WittLift_matOp_apply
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
theorem _root_.solution (A : Matrix ι ι (𝕎 k)) {τ : 𝕎 k →+* 𝕎 k}
    (hτ : ∀ y, (τ y).coeff 0 = y.coeff 0 ^ p ^ e) (x : ι → 𝕎 k) :
    red (matOp A τ x) = resOp A e (red x) := by
  funext i
  simp only [red, matOp_apply, resOp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← WittVector.constantCoeff_apply, map_sum]
  simp [WittVector.mul_coeff_zero, hτ]
end GroundTheory.PAdicHodge.WittLift
