-- Prove2me | solution 2 for GlobalTheory.ThetaObjCompare.sameCoset_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:16.459557+00:00
-- url     : https://prove2.me/submissions/8937ebbd-8436-476b-abb1-0b6f5afd359f

import Mathlib
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_c7.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaCosetLabels
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_5e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancel
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_7e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotMemBasicOpenOfGeom
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
open GlobalTheory GlobalTheory.ThetaObjCompare
variable {g n N' : ℕ} {R : Type} [CommRing R]
namespace GlobalTheory.ThetaObjCompare
theorem _root_.solution (h : n ∣ N') (hN : N' ≠ 0) (a c : Lab g (N' ^ 2)) :
    SameCoset n N' a c ↔ ∃ d, a = c + (N' / n) • d := by
  refine ⟨fun H => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := h
    have hn : n ≠ 0 := left_ne_zero_of_mul hN
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)]
    have key : ∀ i, ∃ d : ZMod ((n * r) ^ 2), a i = c i + r • d := fun i => by
      rw [SameCoset, smul_smul] at H
      have Hi := congrFun H i
      rw [Pi.smul_apply, nsmul_eq_mul, Pi.sub_apply, Pi.zero_apply] at Hi
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective (a i - c i)
      have h0 : (((n * (n * r) : ℕ) * z : ℤ) : ZMod ((n * r) ^ 2)) = 0 := by
        rw [Int.cast_mul, Int.cast_natCast, hz]; exact Hi
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have h2 : ((n * (n * r) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast mul_ne_zero hn hN
      obtain ⟨d, rfl⟩ : (r : ℤ) ∣ z := (mul_dvd_mul_iff_left h2).1 (by
        rwa [show ((n * (n * r) : ℕ) : ℤ) * r = (((n * r) ^ 2 : ℕ) : ℤ) by push_cast; ring])
      refine ⟨(d : ZMod _), ?_⟩
      rw [nsmul_eq_mul]; push_cast at hz; linear_combination -hz
    choose d hd using key
    exact ⟨d, funext hd⟩
  · rintro ⟨d, rfl⟩
    rw [SameCoset, add_sub_cancel_left, smul_smul, smul_smul, show n * N' * (N' / n) = N' ^ 2 by
      rw [mul_right_comm, Nat.mul_div_cancel' h, sq]]
    funext i; simp [-Nat.cast_pow]
end GlobalTheory.ThetaObjCompare
