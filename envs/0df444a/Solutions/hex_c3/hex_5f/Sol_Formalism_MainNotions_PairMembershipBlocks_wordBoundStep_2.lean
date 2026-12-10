-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.wordBoundStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:30.876173+00:00
-- url     : https://prove2.me/submissions/10644ce2-c1ec-4dcf-95ee-cfaae8e637c8

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound
import Theorems.hex_5a.hex_d7.Thm_Formalism_MainNotions_PairMembershipBlocks_posU_mem
import Theorems.hex_e1.hex_06.Thm_Formalism_MainNotions_PairMembershipBlocks_Bo_ge
import Theorems.hex_e3.hex_ce.Thm_Formalism_MainNotions_PairMembershipBlocks_wordLoss_le
import Theorems.hex_af.hex_f8.Thm_Formalism_MainNotions_PairMembershipBlocks_size_arith
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_45.hex_16.Thm_Formalism_MainNotions_Pf14_flatDeg_bounds
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic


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
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (C CLa : ℝ) (hC : 16 ≤ C) : WordBoundStep C CLa := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K _ _ hk hrk
    F nb B hD l _ hc jz u hu
  obtain ⟨_, H, hF, _⟩ := hD
  have hB := hyps_basic (by linarith : (1 : ℝ) ≤ C) H
  obtain ⟨h1, h2, _, h4, h5, h6, _, _, _, _, _, h12⟩ := H
  obtain ⟨hTT, hV, hG, _⟩ := hF
  have hr1 : 1 ≤ r := by omega
  have ha0 : (0 : ℝ) ≤ a := by linarith [hB.two_le_a]
  obtain ⟨hx, hW⟩ := posU_mem hV hr1 jz u hu
  set xx := posU F (F.LLset jz).card jz u with hxx

  have hw := wordLoss_le (Fr := F) l c0 hc jz u
  have hcard : ((F.letters jz).card : ℝ) ≤ (orbitWindowCount r de h x : ℝ) := by exact_mod_cast hV.2.2.2.2.2.2.2.1 jz
  have hw2 : wordLoss F l jz u ≤ 2 * (orbitWindowCount r de h x : ℝ) * c0 := by
    have := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg c0 : (0 : ℝ) ≤ c0)
    linarith

  have hdeg : ∀ s ∈ F.TT, a ≤ (flatDeg lam0 s : ℝ) := by
    intro s hs
    rw [hTT] at hs
    exact (flatDeg_bounds (by have := hB.m_ge; omega) ha0 h5 s hs).1
  have hBo := Bo_ge hV hr1 p (by omega) (flatDeg lam0) a hdeg (goodG' r de h x) jz xx (le_of_lt (hG jz)) hx hW

  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hQ1 : (1 : ℝ) ≤ (p : ℝ) ^ goodG' r de h x := one_le_pow₀ hp1
  have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hNN : (1 : ℝ) ≤ (TT.card : ℝ) := by exact_mod_cast hB.N_pos
  have hY0 : (0 : ℝ) < Y := by linarith [hB.two_le_Y]
  have hN1 : ((orbitWindowCount r de h x : ℕ) : ℝ) ≤ (r : ℝ) * TT.card := by
    have : orbitWindowCount r de h x ≤ r * TT.card := le_trans (Nat.le_self_pow (by norm_num) _) h4
    exact_mod_cast this
  have hs := size_arith C ((m + 1 : ℕ) : ℝ) r TT.card ((p : ℝ) ^ goodG' r de h x) cStar c0 (2 * r * n' * cpp) Y
    (orbitWindowCount r de h x : ℝ) hC hk1 hrr hNN hQ1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hY0.le
    (Nat.cast_nonneg _) hN1
  have hsa := le_trans hs h12
  have hkk : ((r + K : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [hk]
  have hden : 0 < Y * ((r + K : ℕ) : ℝ) ^ 2 := by rw [hkk]; positivity
  have hQ0 : 0 < (p : ℝ) ^ goodG' r de h x := by linarith
  have hfl : ((16 * orbitWindowCount r de h x * c0 : ℕ) : ℤ) ≤ sl p F (flatDeg lam0) Y (r + K) jz xx := by
    unfold sl
    rw [Int.le_floor, le_div_iff₀ hden]
    refine le_trans ?_ hBo
    rw [le_div_iff₀ hQ0, hkk]
    push_cast
    push_cast at hsa
    linarith
  have hfl' : ((16 * orbitWindowCount r de h x * c0 : ℕ) : ℝ) ≤ (sl p F (flatDeg lam0) Y (r + K) jz xx : ℝ) := by
    exact_mod_cast hfl
  push_cast at hfl'
  linarith
end Formalism.MainNotions.PairMembershipBlocks
