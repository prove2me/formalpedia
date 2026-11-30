-- Prove2me | solution 1 for IOM.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T15:29:40.685069+00:00
-- url     : https://prove2.me/submissions/a501e528-fa1c-4269-b134-f8e3d202ca7f

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_e2.hex_8f.Thm_IOM_lemma_2
import Theorems.hex_2d.hex_44.Thm_IOM_alphaMax_eq

set_option maxRecDepth 100000

theorem solution (r : ℕ) (hr : r ≤ 2 ^ 32 - 1) (N₁ N₂ : IOM.Bits) (ℓN : ℕ) (hne : N₁ ≠ N₂)
    (hN₁ : IOM.ValidNonce N₁) (hN₂ : IOM.ValidNonce N₂) (h₁ : N₁.length ≠ 96) (h₂ : N₂.length ≠ 96)
    (hℓ₁ : IOM.blockLen 128 N₁ ≤ ℓN) (hℓ₂ : IOM.blockLen 128 N₂ ≤ ℓN) :
    IOM.probL (fun L => IOM.Coll L r N₁ N₂) ≤ 2 ^ 22 * (ℓN + 1) / 2 ^ 128 := by
  have h := IOM.lemma_2 r hr N₁ N₂ ℓN hne hN₁ hN₂ h₁ h₂ hℓ₁ hℓ₂
  have hmax := (IOM.alphaMax_eq).1
  have hle : IOM.alpha r ≤ IOM.alphaMax := by
    unfold IOM.alphaMax
    exact Finset.le_sup (f := IOM.alpha) (Finset.mem_range.2 (by omega))
  have h22 : (IOM.alpha r : ℝ) ≤ 2 ^ 22 := by
    have : IOM.alpha r ≤ 2 ^ 22 := by rw [hmax] at hle; omega
    exact_mod_cast this
  refine h.trans ?_
  have hpos : (0 : ℝ) < (ℓN : ℝ) + 1 := by exact_mod_cast Nat.succ_pos ℓN
  have := mul_le_mul_of_nonneg_right h22 hpos.le
  exact div_le_div_of_nonneg_right this (pow_nonneg (by norm_num) _)
