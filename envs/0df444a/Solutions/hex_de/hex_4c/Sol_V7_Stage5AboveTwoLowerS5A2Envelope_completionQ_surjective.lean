-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:01:38.290782+00:00
-- url     : https://prove2.me/submissions/10ebc1ea-01ef-4691-b0e6-352e67ee224d

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_e7.hex_f0.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionSign_sq
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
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
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (hxi₁ : ∀ i < T, data₁.xi i = 1 ∨ data₁.xi i = -1)
    (hxi₂ : ∀ i < T, data₂.xi i = 1 ∨ data₂.xi i = -1) :
    Function.Surjective (completionQ data₁ data₂ hdistinct₁ hdistinct₂) := by
  intro y
  let π := completionPerm data₁ data₂ hdistinct₁ hdistinct₂
  let x : Point d := fun j =>
    completionSign data₁ data₂ (π j) * y (π j)
  refine ⟨x, ?_⟩
  funext k
  have hs := completionSign_sq data₁ data₂ hxi₁ hxi₂ k
  unfold completionQ
  dsimp [x, π]
  rw [Equiv.apply_symm_apply]
  rw [show completionSign data₁ data₂ k *
      (completionSign data₁ data₂ k * y k) =
      (completionSign data₁ data₂ k) ^ (2 : ℕ) * y k by ring,
    hs, one_mul]
end V7.Stage5AboveTwoLowerS5A2Envelope
