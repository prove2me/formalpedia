-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ExtRobba.mul_natCast_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:03:02.335736+00:00
-- url     : https://prove2.me/submissions/1889a060-8832-4ce9-b9c0-00f60c40b25c

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_92.hex_5d.Thm_GroundTheory_PAdicHodge_ExtRobba_natCast_eq_tmul_left
import Theorems.hex_22.hex_69.Thm_GroundTheory_PAdicHodge_ExtRobba_natCast_eq_tmul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (a : WittOver p ι) (o : normInteger K) (n : ℕ) :
    (a * (n : WittOver p ι)) ⊗ₜ o = a ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] ((n : normInteger K) * o) := by
  calc (a * (n : WittOver p ι)) ⊗ₜ o
      = (a ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] o) * ((n : WittOver p ι) ⊗ₜ (1 : normInteger K)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    _ = (a ⊗ₜ o) * (n : Gamma p ι) := by rw [natCast_eq_tmul_left]
    _ = (a ⊗ₜ o) * ((1 : WittOver p ι) ⊗ₜ (n : normInteger K)) := by rw [natCast_eq_tmul_right]
    _ = a ⊗ₜ ((n : normInteger K) * o) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm]
end GroundTheory.PAdicHodge.ExtRobba
