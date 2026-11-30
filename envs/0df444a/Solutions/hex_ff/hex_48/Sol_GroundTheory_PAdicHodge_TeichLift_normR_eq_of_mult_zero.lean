-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.normR_eq_of_mult_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:07:49.168818+00:00
-- url     : https://prove2.me/submissions/f5549957-65c2-4a68-aa97-472379214db8

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_b7.hex_50.Thm_GroundTheory_PAdicHodge_TeichLift_lowIdx_const_of_mult_zero
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_a0.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_eq_zero_of_mul_pow
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaExt ρ0} (hx : x ≠ 0)
    (h : ∀ σ : ℝ, 0 < σ → σ < ρ0 → T.mult x σ = 0) {ρ ρ1 : ℝ} (hρ : 0 < ρ) (hρρ1 : ρ ≤ ρ1)
    (hρ1 : ρ1 < ρ0) : T.normR x ρ = T.normR x ρ1 * (ρ / ρ1) ^ T.lowIdx x ρ1 := by
  set ρ2 := (ρ1 + (ρ0 : ℝ)) / 2 with hρ2
  have hρ2a : ρ1 < ρ2 := by rw [hρ2]; linarith
  have hρ2b : ρ2 ≤ ρ0 := by rw [hρ2]; linarith
  have hρ1pos : 0 < ρ1 := hρ.trans_le hρρ1
  obtain ⟨c, hc⟩ := T.exists_approx_norm hx ⟨ρ, hρ, (hρρ1.trans hρ1.le)⟩
    ⟨ρ2, by linarith, hρ2b⟩ (show ρ ≤ ρ2 by linarith)
  have key : ∀ σ : ℝ, ρ ≤ σ → σ ≤ ρ1 → T.normR x σ =
      ‖T.coeffB c (T.lowIdx x σ)‖ * σ ^ T.lowIdx x σ := by
    intro σ h1 h2
    have hσ0 : 0 < σ := hρ.trans_le h1
    set s : Set.Ioc (0 : ℝ) ρ0 := ⟨σ, hσ0, (h2.trans hρ1.le)⟩
    have hcs := hc s h1 (by show σ ≤ ρ2; linarith)
    have hidx := T.idx_eq_of_approx hx ⟨hσ0, h2.trans_lt hρ1⟩ (η := ρ2 - σ) (by linarith)
      (by linarith) fun τ hτ1 hτ2 => hc τ (h1.trans hτ1) (by linarith)
    have hc0 : T.coeffB c ≠ 0 := by
      intro h0
      have := T.coe_ne_zero_of_approx hcs
      obtain ⟨N, y, hy⟩ := IsLocalization.Away.surj T.π (c : T.B)
      have hy0 : y ≠ 0 := by rintro rfl; exact this (T.eq_zero_of_mul_pow (by rw [hy, map_zero]))
      rw [T.coeffB_eq hy] at h0
      apply hy0
      refine (T.zcoeff_eq_zero_iff y).1 (funext fun k => ?_)
      have := congrFun h0 (k - N)
      simpa using this
    rw [T.normR_eq x s, ← T.extNorm_eq_of_lt hcs, extNorm_coe, hidx.1]
    exact (lowIndex_mem hσ0 (T.convergesAt_rad ρ0 c s) hc0).symm
  have hconst := T.lowIdx_const_of_mult_zero hx h hρ hρρ1 hρ1
  rw [key ρ le_rfl hρρ1, key ρ1 hρρ1 le_rfl, hconst, div_zpow, mul_assoc,
    mul_div_assoc', mul_div_cancel_left₀ _ (zpow_pos hρ1pos _).ne']
end GroundTheory.PAdicHodge.TeichLift
