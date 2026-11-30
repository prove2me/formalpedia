-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.partialH_convex_oneLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:53:50.813454+00:00
-- url     : https://prove2.me/submissions/c7d76b38-18bf-40d5-a60b-6ce04356a71d

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Theorems.hex_5e.hex_48.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialG_convex
import Theorems.hex_bd.hex_b8.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialG_oneLipschitz
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d3.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_convexOn_lpNorm
import Theorems.hex_d7.hex_57.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_add_le
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    {t : ℕ} (hp : 1 ≤ p) (ht : t < T)
    (hsteps : ∀ s < T, (data.xi s = 1 ∨ data.xi s = -1) ∧
      ResistingMaximumAt data s)
    (hH : ∀ x, data.partialH t x =
      max (data.partialG t x / 2) (lpNorm p x - 3 / 2)) :
    O3.IsConvexObjective (data.partialH t) ∧
      IsOneLipschitz p (data.partialH t) := by
  have hGconv := partialG_convex data ht hsteps
  have hGlip := partialG_oneLipschitz data hp ht hsteps
  have hNconv := convexOn_lpNorm (d := d) hp
  constructor
  · unfold O3.IsConvexObjective at hGconv ⊢
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    rw [hH, hH, hH]
    apply max_le
    · have hg := hGconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hxmax := le_max_left (data.partialG t x / 2) (lpNorm p x - 3 / 2)
      have hymax := le_max_left (data.partialG t y / 2) (lpNorm p y - 3 / 2)
      simp only [smul_eq_mul] at hg ⊢
      nlinarith
    · have hn := hNconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hxmax := le_max_right (data.partialG t x / 2) (lpNorm p x - 3 / 2)
      have hymax := le_max_right (data.partialG t y / 2) (lpNorm p y - 3 / 2)
      have hconst := congrArg (fun c : ℝ ↦ c * (3 / 2 : ℝ)) hab
      simp only [smul_eq_mul] at hn ⊢
      nlinarith
  · intro x y
    rw [hH, hH]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · have hg := hGlip x y
      have hn := O3.lpNorm_nonneg p (x - y)
      rw [show data.partialG t x / 2 - data.partialG t y / 2 =
        (data.partialG t x - data.partialG t y) / 2 by ring]
      rw [abs_div]
      norm_num
      nlinarith
    · have hxy := lpNorm_add_le hp (x - y) y
      have hyx := lpNorm_add_le hp (y - x) x
      have hneg : lpNorm p (y - x) = lpNorm p (x - y) := by
        rw [show y - x = -(x - y) by module]
        change O3.lpNorm p (-(x - y)) = O3.lpNorm p (x - y)
        simpa using O3.Stage2RouteC.lpNorm_smul hp (-1 : ℝ) (x - y)
      rw [show x - y + y = x by module] at hxy
      rw [show y - x + x = y by module, hneg] at hyx
      rw [show lpNorm p x - 3 / 2 - (lpNorm p y - 3 / 2) =
        lpNorm p x - lpNorm p y by ring]
      exact abs_le.2 ⟨by linarith, by linarith⟩
end V7.Stage5AboveTwoLowerS5A2Envelope
