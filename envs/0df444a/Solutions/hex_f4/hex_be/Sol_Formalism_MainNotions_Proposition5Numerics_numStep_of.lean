-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.numStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:48:36.229542+00:00
-- url     : https://prove2.me/submissions/d6824536-ae39-4194-9121-3388a80e0a2b

import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Theorems.hex_d7.hex_04.Thm_Formalism_MainNotions_Proposition5Numerics_nb_of
import Theorems.hex_b3.hex_e7.Thm_Formalism_MainNotions_Proposition5Numerics_kapFl_le
import Theorems.hex_b5.hex_fd.Thm_Formalism_MainNotions_Proposition5Numerics_numAt_of
import Theorems.hex_8d.hex_e0.Thm_Formalism_CountingSumsFrames_Top_paramsII0
import Theorems.hex_2c.hex_ef.Thm_Formalism_CountingSumsFrames_Top_paramsII5
import Theorems.hex_07.hex_97.Thm_Formalism_MainNotions_Pf14_counting_hypotheses_of_hyps
import Theorems.hex_45.hex_16.Thm_Formalism_MainNotions_Pf14_flatDeg_bounds
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_Pf14_hyps_mono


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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → ∀ CLa : ℝ, NumStep C 20 CLa := by
  obtain ⟨C0, hC0, H0⟩ := Formalism.CountingSumsFrames.Top.paramsII0 1 1 le_rfl le_rfl
  obtain ⟨C5, hC5, H5⟩ := Formalism.CountingSumsFrames.Top.paramsII5 1 1 le_rfl le_rfl
  refine ⟨max (max C0 C5) 10, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro C hC CLa p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K _ _
    hk F nb B hD
  obtain ⟨_, H, hF, _, _, _⟩ := hD
  have hC0' : C0 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC
  have hC5' : C5 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC
  have hC10 : 10 ≤ C := le_trans (le_max_right _ _) hC
  have hC1 : 1 ≤ C := by linarith
  have hB := hyps_basic hC1 H
  have hnb := nb_of hC1 H
  have cg0 := counting_hypotheses_of_hyps hC0 (hyps_mono hC0 hC0' H) 0 (Nat.zero_le _) (Nat.zero_le _)
  have cg5 := counting_hypotheses_of_hyps hC5 (hyps_mono hC5 hC5' H) 0 (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨h1, h2, h3, _, h5, _, _, _, _, h10, h11, _⟩ := H
  have ha0 : 0 ≤ a := by linarith [hnb.two_le_a]
  have hfd := fun s hs => flatDeg_bounds (by have := hB.m_ge; omega) ha0 h5 s hs
  have hcPe : ((cPrime n' r TT.card c0 cpp cStar : ℕ) : ℝ) = Formalism.CountingSumsFrames.cPrII r TT.card n' c0 cpp cStar := by
    unfold cPrime Formalism.CountingSumsFrames.cPrII Formalism.CountingSumsFrames.omII
    push_cast
    ring
  have hcS : (cStar : ℝ) ≤ ((cPrime n' r TT.card c0 cpp cStar : ℕ) : ℝ) := by
    have : cStar ≤ cPrime n' r TT.card c0 cpp cStar := by unfold cPrime; omega
    exact_mod_cast this
  have h11' : 8 * ((Dp : ℝ) + 1) ≤ (cStar : ℝ) := by exact_mod_cast h11
  have hcP : 80 * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a) <
      ((cPrime n' r TT.card c0 cpp cStar : ℕ) : ℝ) := by
    have e : C * (TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a =
        C * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a) := by ring
    have e2 : 10 * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a) ≤
        C * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a) :=
      mul_le_mul_of_nonneg_right hC10 (by linarith [hnb.one_le_Lg])
    linarith
  rw [hk] at cg0 cg5
  have A5 := (H5 p r TT.card (orbitWindowCount r de h x) 0 1 (r + K) n' L₁ (goodG' r de h x) Y a c0 cpp Dp cStar cg5).2.1
  have A0 := (H0 p r TT.card (orbitWindowCount r de h x) 0 1 (r + K) n' L₁ (goodG' r de h x) Y a 0 c0 cpp Dp cStar cg0
    le_rfl (by unfold Formalism.CountingSumsFrames.QII; positivity)).2.1
  refine ⟨hnb.one_le_Lg, kapFl_le (by omega) hnb.two_le_a hnb.one_le_log hfd, ?_⟩
  refine numAt_of hk hF (by omega) h2 (by have := h3.2.1; omega) hnb hfd hcP A5 ?_
  intro Bb hBb
  have q := (A0 Bb hBb).1
  rw [hcPe]
  have n1 : 0 ≤ 24 * (((orbitWindowCount r de h x : ℕ) : ℝ) + r) * c0 := by positivity
  have n2 : 0 ≤ Formalism.CountingSumsFrames.mStarII (orbitWindowCount r de h x) (r + K) (Formalism.CountingSumsFrames.QII p (goodG' r de h x))
      (Formalism.CountingSumsFrames.cPrII r TT.card n' c0 cpp cStar) 0 := by
    unfold Formalism.CountingSumsFrames.mStarII Formalism.CountingSumsFrames.cPrII Formalism.CountingSumsFrames.omII Formalism.CountingSumsFrames.QII
    positivity
  linarith
end Formalism.MainNotions.Proposition5Numerics
