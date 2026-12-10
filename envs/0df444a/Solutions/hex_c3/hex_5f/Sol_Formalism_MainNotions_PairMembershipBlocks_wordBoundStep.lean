-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.wordBoundStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:55:41.427309+00:00
-- url     : https://prove2.me/submissions/10e7eba0-e55d-479f-9a89-604235220e12

import Theorems.hex_e1.hex_06.Thm_Formalism_MainNotions_PairMembershipBlocks_Bo_ge
import Theorems.hex_e3.hex_ce.Thm_Formalism_MainNotions_PairMembershipBlocks_wordLoss_le
import Theorems.hex_5a.hex_d7.Thm_Formalism_MainNotions_PairMembershipBlocks_posU_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem wbs_key (C k r N Q S Y a N1 c0 : ℝ) (hC : 16 ≤ C) (hk : 1 ≤ k) (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hN1 : N1 ≤ r * N) (hQ : 1 ≤ Q) (hY : 0 ≤ Y) (hc0 : 0 ≤ c0) (hN1n : 0 ≤ N1) (hS : r * N * c0 ≤ S)
    (h : C * k ^ 3 * r ^ 2 * N * Q ^ 5 * S * Y ≤ a) : 16 * N1 * c0 * (Y * k ^ 2) * Q ≤ a := by
  have hQ4 : 1 ≤ Q ^ 4 := one_le_pow₀ hQ
  have hS0 : 0 ≤ S := le_trans (by positivity) hS
  have h1 : N1 * c0 ≤ S := le_trans (mul_le_mul_of_nonneg_right hN1 hc0) hS
  have hm : 1 ≤ k * r ^ 2 * N * Q ^ 4 := by
    have : (1:ℝ) ≤ r ^ 2 := one_le_pow₀ hr
    calc (1:ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ k * r ^ 2 * N * Q ^ 4 := by gcongr
  have hYk : 0 ≤ Y * k ^ 2 * Q := by positivity
  calc 16 * N1 * c0 * (Y * k ^ 2) * Q = 16 * (N1 * c0) * (Y * k ^ 2 * Q) := by ring
    _ ≤ 16 * S * (Y * k ^ 2 * Q) := by gcongr
    _ ≤ C * S * (Y * k ^ 2 * Q) * (k * r ^ 2 * N * Q ^ 4) := by
        have : 16 * S * (Y * k ^ 2 * Q) ≤ C * S * (Y * k ^ 2 * Q) := by gcongr
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ C) hS0) hYk]
    _ = C * k ^ 3 * r ^ 2 * N * Q ^ 5 * S * Y := by ring
    _ ≤ a := h

theorem solution (C CLa : ℝ) (hC : 16 ≤ C) : WordBoundStep C CLa := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar
    K _ _ hk hrk F nb B hD l hl hc jz u hu
  obtain ⟨_, hH, hF, _⟩ := hD
  obtain ⟨hp13, hr2, _, hN1sq, hWt, hrY, _, _, _, _, hcs, hmain⟩ := hH
  obtain ⟨hTT, hV, hG, _, _⟩ := hF
  set N₁ := orbitWindowCount r de h x with hN₁
  set G' := goodG' r de h x with hG'
  have hpos := Formalism.MainNotions.PairMembershipBlocks.posU_mem hV (by omega) jz u hu
  obtain ⟨hBW, _, hTb⟩ := hWt
  have hdeg : ∀ s ∈ F.TT, a ≤ (flatDeg lam0 s : ℝ) := by
    intro s hs
    rw [hTT] at hs
    obtain ⟨h1, h2, _, _⟩ := hTb s hs
    obtain ⟨e0, _, emid⟩ := (hBW s).1 hs
    have hm2 : 1 < m := by omega
    have e1 := emid ⟨1, by omega⟩ (by simp) (by simp; omega)
    unfold flatDeg
    have e2 : (⟨1, by omega⟩ : Fin (m + 1)) = 1 := Fin.ext (by rw [Fin.val_one']; exact (Nat.mod_eq_of_lt (by omega)).symm)
    rw [e2] at e1
    have e3 := (abs_le.mp e1).2
    have : lam0 s 0 - lam0 s 1 ≥ aT s - cpp := by
      rw [e0]; omega
    have h3 : ((aT s - cpp : ℤ) : ℝ) ≤ ((lam0 s 0 - lam0 s 1).toNat : ℤ) := by
      exact_mod_cast le_trans this (Int.self_le_toNat _)
    push_cast at h3
    have : ((((lam0 s 0 - lam0 s 1).toNat : ℕ) : ℤ) : ℝ) = (((lam0 s 0 - lam0 s 1).toNat : ℕ) : ℝ) := by norm_cast
    linarith
  have hBo := Formalism.MainNotions.PairMembershipBlocks.Bo_ge hV (by omega) p (by omega) (flatDeg lam0) a hdeg G'
    jz _ (le_of_lt (hG jz)) hpos.1 hpos.2
  have hwl := Formalism.MainNotions.PairMembershipBlocks.wordLoss_le (Fr := F) l c0 hc jz u
  have hcard : (F.letters jz).card ≤ N₁ := hV.2.2.2.2.2.2.2.1 jz
  -- TT nonempty
  have hNpos : 1 ≤ TT.card := by
    have := hpos.1
    unfold Frames.letters at this
    rw [Finset.mem_filter, hTT] at this
    exact Finset.card_pos.mpr ⟨_, this.2⟩
  have hN1le : N₁ ≤ r * TT.card := by
    rcases Nat.eq_zero_or_pos N₁ with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · exact le_trans (Nat.le_mul_self N₁) (by simpa [sq] using hN1sq)
  have hkR : ((m + 1 : ℕ) : ℝ) = ((r + K : ℕ) : ℝ) := by rw [hk]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ G' := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  have hYpos : 0 < Y := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < r)) hrY
  have hkpos : (1 : ℝ) ≤ ((r + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + K)
  have hkey := wbs_key C ((r + K : ℕ) : ℝ) r TT.card ((p : ℝ) ^ G')
    ((cStar : ℝ) + ((r : ℝ) * TT.card * c0 + 2 * r * n' * cpp)) Y a N₁ c0 hC hkpos
    (by exact_mod_cast (by omega : 1 ≤ r)) (by exact_mod_cast hNpos) (by exact_mod_cast hN1le) hp1 hYpos.le
    (by positivity) (by positivity) (by have := (by positivity : (0:ℝ) ≤ cStar + 2 * r * n' * cpp); linarith)
    (by rw [← hkR]; exact hmain)
  have hYk : 0 < Y * ((r + K : ℕ) : ℝ) ^ 2 := by positivity
  have hQpos : 0 < (p : ℝ) ^ G' := by linarith
  have hBo2 : (16 * N₁ * c0 : ℝ) ≤ Bo p F (flatDeg lam0) jz (posU F (F.LLset jz).card jz u) / (Y * ((r + K : ℕ) : ℝ) ^ 2) := by
    rw [le_div_iff₀ hYk]
    have : 16 * N₁ * c0 * (Y * ((r + K : ℕ) : ℝ) ^ 2) ≤ a / (p : ℝ) ^ G' := by
      rw [le_div_iff₀ hQpos]; exact hkey
    linarith
  have hsl : ((16 * N₁ * c0 : ℕ) : ℤ) ≤ sl p F (flatDeg lam0) Y (r + K) jz (posU F (F.LLset jz).card jz u) := by
    unfold sl
    apply Int.le_floor.mpr
    push_cast at hBo2 ⊢
    exact hBo2
  have hsl' : ((16 * N₁ * c0 : ℕ) : ℝ) ≤ (sl p F (flatDeg lam0) Y (r + K) jz (posU F (F.LLset jz).card jz u) : ℝ) := by
    exact_mod_cast hsl
  push_cast at hsl'
  have hc1 : ((F.letters jz).card : ℝ) ≤ N₁ := by exact_mod_cast hcard
  have : 2 * ((F.letters jz).card : ℝ) * c0 ≤ 2 * N₁ * c0 := by gcongr
  linarith
