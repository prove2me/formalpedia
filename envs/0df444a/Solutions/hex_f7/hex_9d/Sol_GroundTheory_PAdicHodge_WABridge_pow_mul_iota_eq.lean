-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.pow_mul_iota_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:29:38.878305+00:00
-- url     : https://prove2.me/submissions/c3e6f585-7c57-4346-89bf-338428de3518

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_b1.hex_b4.Thm_GroundTheory_PAdicHodge_WABridge_evalB_zero_eq
import Theorems.hex_d8.hex_79.Thm_GroundTheory_PAdicHodge_WABridge_evalB_iota_acris
import Theorems.hex_96.hex_81.Thm_GroundTheory_PAdicHodge_WABridge_iotaQ_algebraMap_acrisZero
import Theorems.hex_7d.hex_c5.Thm_GroundTheory_PAdicHodge_WABridge_iotaQ_mem_acrisQ
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_1e.hex_90.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_evalB_toBDeRhamPlus
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_32.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_zero
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_e6.hex_6f.Thm_GroundTheory_PAdicHodge_WAEval_coe_pUnit
import Theorems.hex_2a.hex_91.Thm_GroundTheory_PAdicHodge_WAEval_exists_evalB_iota_eq_zpow
import Theorems.hex_d4.hex_9a.Thm_GroundTheory_PAdicHodge_WAEval_iota_awayToExt
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_fb.hex_b7.Thm_GroundTheory_PAdicHodge_smodEq_span_singleton_pow_iff
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_f8.hex_2f.Thm_P2M_GroundTheory_Variant__N1_smodEq_span_singleton_pow_iff_1a3f4e200796
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
set_option maxHeartbeats 1000000
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (hρ : (p : ℝ)⁻¹ < ρ) {w : (𝓣).RobbaExt ρ} {c : ACris ℂ_[p] p} (j : ℕ)
    (s : ℕ → 𝔸)
    (hs : ∀ N : ℕ, (𝓣).extNorm ρ (inversePRadius p hρ) (w - awayToExt p ρ (s N)) ≤ (p : ℝ) ^ (-(N : ℤ)))
    (hmem : ∀ N, (p : 𝔸) ^ j * s N ∈ ACrisZero ℂ_[p] p)
    (hc : ∀ N, ∃ d : ACris ℂ_[p] p,
      c - algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) ⟨_, hmem N⟩ = (p : ACris ℂ_[p] p) ^ N * d) :
    (p : 𝔹) ^ j * iota p hρ w = ACris.iota ℂ_[p] p c := by
  refine evalB_ext fun n => ?_
  rcases n with _ | m
  · exact evalB_zero_eq _ _
  set Q := 𝔸 ⧸ RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p) ^ (m + 1)
  set D : Q := evalB ℂ_[p] p (m + 1) ((p : 𝔹) ^ j * iota p hρ w) -
    evalB ℂ_[p] p (m + 1) (ACris.iota ℂ_[p] p c) with hDdef
  have hD : ∀ N : ℕ, ∃ e ∈ acrisQ ℂ_[p] p (m + 1), D = (p : Q) ^ N * e := by
    intro N
    have hw := hs (N + m)
    have hw' : (𝓣).extNorm ρ (inversePRadius p hρ) (w - awayToExt p ρ (s (N + m))) ≤
        (p : ℝ) ^ (-((N + m : ℕ) : ℤ)) := hw
    obtain ⟨y, hy⟩ := exists_evalB_iota_eq_zpow hρ hw' m
    obtain ⟨d, hd⟩ := hc (N + m)
    have hexp : (((N + m : ℕ) : ℤ) - (m : ℤ)) = (N : ℤ) := by push_cast; ring
    have e1 : iota p hρ (w - awayToExt p ρ (s (N + m))) =
        iota p hρ w - toBDeRhamPlus (normInteger ℂ_[p]) p (s (N + m)) := by
      rw [map_sub, iota_awayToExt]
    have e2 : ((pUnit p ^ (((N + m : ℕ) : ℤ) - (m : ℤ)) : 𝔸ˣ) : 𝔸) = (p : 𝔸) ^ N := by
      rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val, coe_pUnit, map_natCast]
    rw [e1, e2] at hy
    have h1 : evalB ℂ_[p] p (m + 1) (iota p hρ w) = Ideal.Quotient.mk _ (s (N + m)) +
        (p : Q) ^ N * Ideal.Quotient.mk _ (algebraMap _ 𝔸 y) := by
      have h2 := hy
      rw [map_sub, evalB_toBDeRhamPlus] at h2
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, ← map_mul, ← h2]
      ring
    have hc' : c = algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) ⟨_, hmem (N + m)⟩ +
        (p : ACris ℂ_[p] p) ^ (N + m) * d := by rw [← hd]; ring
    refine ⟨(p : Q) ^ j * Ideal.Quotient.mk _ (algebraMap _ 𝔸 y) -
      (p : Q) ^ m * ACris.iotaQ ℂ_[p] p (m + 1) d, ?_, ?_⟩
    · refine Subring.sub_mem _ (Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ p) _)
        (latticeQ_le _ ⟨y, rfl⟩)) (Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ p) _)
        (iotaQ_mem_acrisQ _ _))
    · have h3 : evalB ℂ_[p] p (m + 1) (ACris.iota ℂ_[p] p c) =
          (p : Q) ^ j * Ideal.Quotient.mk _ (s (N + m)) +
            (p : Q) ^ (N + m) * ACris.iotaQ ℂ_[p] p (m + 1) d := by
        rw [evalB_iota_acris, hc', map_add, map_mul, map_pow, map_natCast,
          iotaQ_algebraMap_acrisZero]
        simp only [map_mul, map_pow, map_natCast]
      rw [hDdef, map_mul, map_pow, map_natCast, h1, h3]
      ring
  obtain ⟨e0, he0, hDe0⟩ := hD 0
  have hDmem : D ∈ acrisQ ℂ_[p] p (m + 1) := by rw [hDe0, pow_zero, one_mul]; exact he0
  have := isAdicComplete_acrisQ ℂ_[p] p (m + 1)
  have hzero : (⟨D, hDmem⟩ : acrisQ ℂ_[p] p (m + 1)) = 0 := by
    refine IsHausdorff.haus' (I := Ideal.span {(p : acrisQ ℂ_[p] p (m + 1))}) _ fun N => ?_
    rw [smodEq_span_singleton_pow_iff, sub_zero, subring_pow_dvd_iff]
    obtain ⟨e, he, hDe⟩ := hD N
    exact ⟨e, he, hDe⟩
  have h0 : D = 0 := congrArg Subtype.val hzero
  exact sub_eq_zero.1 h0
end GroundTheory.PAdicHodge.WABridge
