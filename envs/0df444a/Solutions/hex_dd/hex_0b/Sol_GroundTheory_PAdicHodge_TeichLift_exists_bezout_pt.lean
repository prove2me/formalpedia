-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_bezout_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:35:16.400743+00:00
-- url     : https://prove2.me/submissions/670efe4e-e71f-4b96-8788-9a901560e926

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Theorems.hex_bd.hex_17.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__InvExt_9ce92caa5aa6
import Theorems.hex_a1.hex_fb.Thm_GroundTheory_PAdicHodge_TeichLift_coe_teich_mul_mem_Econ
import Theorems.hex_99.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_exists_lift_value
import Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe
import Theorems.hex_4e.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_eq_zero_iff
import Theorems.hex_4a.hex_e3.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_eq_normPtExt_4d77a0c2437d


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (P : T.Pt) (hr : T.ptRad P.1 ≤ ρ0) {z : T.RobbaExt ρ0}
    (hz : T.ptEval P.2 hr z ≠ 0) :
    ∃ a b : T.RobbaExt ρ0, a * T.normPtExt P.2 ρ0 + b * z = 1 := by
  set v := (T.ptEval P.2 hr z)⁻¹ with hv
  have hv0 : v ≠ 0 := inv_ne_zero hz
  have hpi : ‖T.ptPi P.2‖ < 1 := by rw [T.norm_ptPi P.2]; exact T.ptRad_lt_one' P.2
  have hpi0 : T.ptPi P.2 ≠ 0 := T.ptPi_ne_zero P.2
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / ‖v‖ by positivity) hpi
  set w := v * T.ptPi P.2 ^ m with hw
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hw, norm_mul, norm_pow]
    rw [lt_div_iff₀ (norm_pos_iff.2 hv0)] at hm
    linarith [mul_comm ‖v‖ (‖T.ptPi P.2‖ ^ m)]
  obtain ⟨zz, hzz, V, hV, hVe⟩ := T.exists_lift_value P.2 hw1
  have hzz1 : ‖zz‖ ≤ 1 := hzz ▸ hw1
  set b : T.RobbaExt ρ0 := ((⟨algebraMap Γ T.B (T.teich zz * V),
    T.coe_teich_mul_mem_Econ hzz1 hV⟩ : T.Econ ρ0) : T.RobbaExt ρ0) * T.πInvExt ρ0 ^ m with hb
  have hbv : T.ptEval P.2 hr b = v := by
    rw [hb, map_mul, map_pow, ptEval_πInvExt, ptEval_coe]
    show T.ptEvalB P.2 (algebraMap Γ T.B (T.teich zz * V)) * _ = v
    rw [ptEvalB_algebraMap, hVe, hw, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hpi0),
      mul_one]
  have h0 : T.ptEval P.2 hr (b * z - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hbv, hv, inv_mul_cancel₀ hz, sub_self]
  obtain ⟨q, hq⟩ := (T.ptEval_eq_zero_iff P.2 hr _).1 h0
  refine ⟨-(T.normUnitInv (ξ := P.1) ρ0 * q), b, ?_⟩
  rw [T.ξExt_eq_normPtExt P.2] at hq
  linear_combination hq
end GroundTheory.PAdicHodge.TeichLift
