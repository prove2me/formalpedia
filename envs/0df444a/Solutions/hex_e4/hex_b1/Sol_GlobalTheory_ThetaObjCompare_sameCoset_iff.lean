-- Prove2me | solution 1 for GlobalTheory.ThetaObjCompare.sameCoset_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:40:12.873602+00:00
-- url     : https://prove2.me/submissions/69c59f15-8eb7-4f19-b6c6-74c3b67186de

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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
open GlobalTheory GlobalTheory.ThetaObjCompare
variable {g n N' : ℕ} {R : Type} [CommRing R]
theorem solution (h : n ∣ N') (hN : N' ≠ 0) (a c : Lab g (N' ^ 2)) :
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
