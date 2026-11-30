-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.toB_fwdSum_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:38:38.25115+00:00
-- url     : https://prove2.me/submissions/2c014659-fb31-49e4-b285-4c656b56f76a

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_56.hex_31.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_toB_eq_fwd
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (c : ℕ) (w : T.B) (K : ℕ) :
    F.toB (F.fwdSum c w K) - algebraMap Γ T.B T.π ^ c * F.fwdSum c w K =
      algebraMap Γ T.B T.π ^ c * w - algebraMap Γ T.B T.π ^ c * (F.fwd c)^[K] w := by
  induction K with
  | zero => simp [fwdSum]
  | succ K ih =>
    have e : F.fwdSum c w (K + 1) = F.fwdSum c w K - (F.fwd c)^[K] w := by
      simp only [fwdSum, Finset.sum_range_succ]; ring
    rw [e, map_sub, F.toB_eq_fwd c ((F.fwd c)^[K] w), ← Function.iterate_succ_apply' (F.fwd c)]
    linear_combination ih
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
