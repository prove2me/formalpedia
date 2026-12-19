-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.coeffB_sub_monoB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:08:32.496333+00:00
-- url     : https://prove2.me/submissions/fabac028-1a51-41a0-a9be-f2b2d6218587

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_a2.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annIoc
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_coreOf
import Theorems.hex_08.hex_87.Thm_GroundTheory_PAdicHodge_TeichLift_eq_of_coeff_eq
import Theorems.hex_2d.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_num_spec
import Theorems.hex_5a.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ofCoeff_add_of_disjoint
import Theorems.hex_00.hex_65.Thm_GroundTheory_PAdicHodge_TeichLift_ofCoeff_coeff
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_63.hex_93.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___pow_mul_teich_43d14c6acc24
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
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annIoc
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annRadOf
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coreVal_coreOf
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (b : T.B) (i : ℤ) (hi : T.coeffB b i ≠ 0) :
    T.coeffB (b - T.monoB i (T.coeffB b i)) = Function.update (T.coeffB b) i 0 := by
  classical
  have hX := T.num_spec b
  set N := T.den b
  set X := T.num b
  have hb' := T.coeffB_eq hX
  have hiN : 0 ≤ i + N := by
    by_contra h
    apply hi
    rw [hb']
    exact T.zcoeff_of_neg _ (not_le.1 h)
  set k0 := (i + N).toNat with hk0def
  have hk0 : (k0 : ℤ) = i + N := Int.toNat_of_nonneg hiN
  set a := T.coeffB b i with hadef
  have ha : T.coeff X k0 = a := by
    rw [hadef, hb']; simp only; rw [← hk0, zcoeff_natCast]
  set f : ℕ → L := Function.update (T.coeff X) k0 0
  have hg : T.ofCoeff (Pi.single k0 a) = T.π ^ k0 * T.teich a :=
    T.eq_of_coeff_eq (funext fun n => by
      rw [coeff_ofCoeff, coeff_π_pow_mul_teich, Pi.single_apply])
  have hXf : X = T.ofCoeff f + T.π ^ k0 * T.teich a := by
    rw [← hg, T.ofCoeff_add_of_disjoint (fun n => by
      by_cases h : n = k0
      · left; rw [h]; simp [f]
      · right; rw [Pi.single_apply, if_neg h])]
    conv_lhs => rw [← T.ofCoeff_coeff X]
    congr 1
    funext n
    by_cases h : n = k0
    · subst h; simp [f, ha]
    · simp [f, h]
  have hd : T.monoB i a * algebraMap Γ T.B T.π ^ N = algebraMap Γ T.B (T.π ^ k0 * T.teich a) := by
    rw [monoB, map_mul, map_pow]
    have e : ((T.piB ^ i : T.Bˣ) : T.B) * algebraMap Γ T.B T.π ^ N = algebraMap Γ T.B T.π ^ k0 := by
      rw [← piB_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        ← Units.val_mul, ← zpow_add, ← zpow_natCast, hk0]
    calc ((T.piB ^ i : T.Bˣ) : T.B) * algebraMap Γ T.B (T.teich a) * algebraMap Γ T.B T.π ^ N
        = (((T.piB ^ i : T.Bˣ) : T.B) * algebraMap Γ T.B T.π ^ N) * algebraMap Γ T.B (T.teich a) := by ring
      _ = _ := by rw [e]
  have hsub : (b - T.monoB i a) * algebraMap Γ T.B T.π ^ N = algebraMap Γ T.B (T.ofCoeff f) := by
    rw [sub_mul, hX, hd, ← map_sub, hXf, add_sub_cancel_right]
  rw [T.coeffB_eq hsub]
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self, ← hk0, zcoeff_natCast, coeff_ofCoeff]
    simp [f]
  · rw [Function.update_of_ne hk, hb']
    simp only
    rcases lt_or_ge (k + N) 0 with hkN | hkN
    · rw [T.zcoeff_of_neg _ hkN, T.zcoeff_of_neg _ hkN]
    · lift k + N to ℕ using hkN with m hm
      rw [zcoeff_natCast, zcoeff_natCast, coeff_ofCoeff]
      have hm' : m ≠ k0 := by
        intro h; apply hk; omega
      simp [f, Function.update_of_ne hm']
end GroundTheory.PAdicHodge.TeichLift
