-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.exists_approx_of_isACrisFraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:57:46.620871+00:00
-- url     : https://prove2.me/submissions/b20e9c0d-ffe0-4ca1-97de-bec4ba57c5d8

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_c1.hex_05.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_sub
import Theorems.hex_aa.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_pow
import Theorems.hex_81.hex_66.Thm_GroundTheory_PAdicHodge_ACris_isACrisFraction_of_mem
import Theorems.hex_88.hex_03.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_norm_le
import Theorems.hex_06.hex_e7.Thm_GroundTheory_PAdicHodge_ACris_norm_sub_pow_sub_le
import Theorems.hex_5f.hex_76.Thm_GroundTheory_PAdicHodge_ACris_norm_p_algCl_lt_one
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_1a.hex_18.Thm_GroundTheory_PAdicHodge_exists_approx_of_pow_sub
import Theorems.hex_a4.hex_8c.Thm_GroundTheory_PAdicHodge_exists_lt_norm_pow_sub_lt
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (m : ℕ) :
    ∀ y : PadicAlgCl p, IsACrisFraction y → ‖y‖ ≤ 1 →
      ∃ u ∈ unramifiedClosure p, ‖y - u‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m := by
  induction m with
  | zero => intro y _ hy1; exact ⟨0, zero_mem _, by rw [sub_zero, pow_zero]; exact hy1⟩
  | succ m ih =>
    intro y hy hy1
    have hp1 := norm_p_algCl_lt_one (p := p)
    obtain ⟨k₀, k₁, hk, hkk⟩ := exists_lt_norm_pow_sub_lt hy1 one_pos (fun k => p ^ k)
    set r := k₁ - k₀ with hr
    have hr1 : 1 ≤ r := by omega
    set z := y ^ p ^ r - y with hz
    have hyr : ‖y ^ p ^ r‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy1
    have hbin := norm_sub_pow_sub_le hp1 hyr hy1 k₀
    have hk1 : (y ^ p ^ r) ^ p ^ k₀ = y ^ p ^ k₁ := by
      rw [← pow_mul, ← pow_add, hr, Nat.sub_add_cancel hk.le]
    rw [hk1] at hbin
    have hz1 : ‖z ^ p ^ k₀‖ < 1 := by
      have e : z ^ p ^ k₀ = (z ^ p ^ k₀ - (y ^ p ^ k₁ - y ^ p ^ k₀)) + (y ^ p ^ k₁ - y ^ p ^ k₀) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hbin.trans_lt hp1) hkk)
    have hz2 : ‖z‖ < 1 := by
      rw [norm_pow] at hz1
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 hz1
    have hzf : IsACrisFraction z := (hy.pow _).sub hy
    have hz3 := hzf.norm_le hz2

    have hyC : ‖(y : ℂ_[p])‖ ≤ 1 := by rw [PadicComplex.norm_extends]; exact hy1
    have hzC : ‖(y : ℂ_[p]) ^ p ^ r - (y : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ 1 := by
      rw [pow_one, ← PadicComplex.coe_natCast, PadicComplex.norm_extends]
      have : (y : ℂ_[p]) ^ p ^ r - (y : ℂ_[p]) = ((y ^ p ^ r - y : PadicAlgCl p) : ℂ_[p]) := by
        simp only [PadicComplex.coe_eq, map_sub, map_pow]
      rw [this, PadicComplex.norm_extends]
      exact hz3
    obtain ⟨u₀, hu₀, hu₀y⟩ := exists_approx_of_pow_sub hyC hr1 hzC
    rw [pow_one, ← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      show (y : ℂ_[p]) - (u₀ : ℂ_[p]) = ((y - u₀ : PadicAlgCl p) : ℂ_[p]) by
        simp only [PadicComplex.coe_eq, map_sub],
      PadicComplex.norm_extends] at hu₀y

    have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    set y' := (y - u₀) * (p : PadicAlgCl p)⁻¹ with hy'
    have hpinv : (p : PadicAlgCl p)⁻¹ ∈ unramifiedClosure p := inv_mem (natCast_mem _ p)
    have hy'f : IsACrisFraction y' := (hy.sub (isACrisFraction_of_mem hu₀)).mul
      (isACrisFraction_of_mem hpinv)
    have hnp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpne
    have hy'1 : ‖y'‖ ≤ 1 := by
      rw [hy', norm_mul, norm_inv]
      rw [← div_eq_mul_inv]
      exact (div_le_one hnp0).2 hu₀y
    obtain ⟨u', hu', hu'y⟩ := ih y' hy'f hy'1
    refine ⟨u₀ + (p : PadicAlgCl p) * u', add_mem hu₀ (mul_mem (natCast_mem _ p) hu'), ?_⟩
    have e : y - (u₀ + (p : PadicAlgCl p) * u') = (p : PadicAlgCl p) * (y' - u') := by
      rw [hy']; field_simp; ring
    rw [e, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hu'y (norm_nonneg _)
end GroundTheory.PAdicHodge.ACris
