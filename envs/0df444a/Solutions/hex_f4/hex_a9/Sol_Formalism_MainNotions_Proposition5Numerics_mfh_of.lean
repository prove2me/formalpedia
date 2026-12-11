-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.mfh_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T05:00:30.113616+00:00
-- url     : https://prove2.me/submissions/e2e38e42-adef-4d22-838f-ab0b748033fc

import Definitions.hex_1b.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ExistsMapOfCoefGe
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_18.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembTop
import Theorems.hex_72.hex_7b.Thm_Formalism_MainNotions_Proposition5Numerics_margin_real
import Theorems.hex_8d.hex_e0.Thm_Formalism_CountingSumsFrames_Top_paramsII0
import Theorems.hex_07.hex_97.Thm_Formalism_MainNotions_Pf14_counting_hypotheses_of_hyps
import Theorems.hex_45.hex_16.Thm_Formalism_MainNotions_Pf14_flatDeg_bounds
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_Pf14_hyps_mono
import Theorems.hex_fc.hex_ce.Thm_Formalism_MainNotions_Proposition5Numerics_Bo_ge
import Theorems.hex_d7.hex_04.Thm_Formalism_MainNotions_Proposition5Numerics_nb_of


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
theorem _root_.solution : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → ∀ CLa : ℝ,
    ∀ (p : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (n' m r : ℕ) [Fact p.Prime] [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ)
    (K : ℕ) [NeZero r] [NeZero K] (_hk : m + 1 = r + K) (F : Frames n' r) (nb : ℕ)
    (B : Fin nb → RRing O n' (r + K)),
    DataII C CLa p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K F nb B →
    MFH p F TT L₁ L₂ (orbitWindowCount r de h x) (goodG' r de h x) (flatDeg lam0) (dT TT lam0) Y (r + K)
      (cPrime n' r TT.card c0 cpp cStar) := by
  obtain ⟨C0, hC0, H0⟩ := Formalism.CountingSumsFrames.Top.paramsII0 1 1 le_rfl le_rfl
  refine ⟨max C0 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro C hC CLa p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r hpF _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K _ _
    hk F nb B hD
  obtain ⟨_, H, hF, _, _, _⟩ := hD
  have hC0' : C0 ≤ C := le_trans (le_max_left _ _) hC
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) hC
  have hB := hyps_basic hC1 H
  have hnb := nb_of hC1 H
  have cg0 := counting_hypotheses_of_hyps hC0 (hyps_mono hC0 hC0' H) 0 (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨h1, h2, h3, _, h5, _, _, _, _, h10, h11, _⟩ := H
  have ha0 : 0 ≤ a := by linarith [hnb.two_le_a]
  have hfd := fun s hs => flatDeg_bounds (by have := hB.m_ge; omega) ha0 h5 s hs
  have hcPe : ((cPrime n' r TT.card c0 cpp cStar : ℕ) : ℝ) = Formalism.CountingSumsFrames.cPrII r TT.card n' c0 cpp cStar := by
    unfold cPrime Formalism.CountingSumsFrames.cPrII Formalism.CountingSumsFrames.omII
    push_cast
    ring
  rw [hk] at cg0
  have A0 := (H0 p r TT.card (orbitWindowCount r de h x) 0 1 (r + K) n' L₁ (goodG' r de h x) Y a 0 c0 cpp Dp cStar cg0
    le_rfl (by unfold Formalism.CountingSumsFrames.QII; positivity)).2.1
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  refine ⟨hpF.out, h2, hF, ?_, ?_, ?_⟩
  · intro s hs
    rw [hF.1] at hs
    unfold dT
    rw [if_pos hs]
  · intro s hs
    rw [hF.1] at hs
    unfold dT
    rw [if_neg hs]
  · intro jj xx hx hW
    have hBo := Bo_ge hF.2.1 (by omega) p (by omega) (flatDeg lam0) a
      (fun s hs => (hfd s (by rw [hF.1] at hs; exact hs)).1) jj xx hx hW
    have hE : (F.fr jj (r - 1) - F.fr (jj - 1) 0).toNat ≤ goodG' r de h x := by
      have := hF.2.2.1 jj
      omega
    have hq : a / Formalism.CountingSumsFrames.QII p (goodG' r de h x) ≤ Bo p F (flatDeg lam0) jj xx := by
      refine le_trans ?_ hBo
      apply div_le_div_of_nonneg_left ha0 (by positivity)
      exact pow_le_pow_right₀ hp1 hE
    have q := (A0 _ hq).1
    have n1 : 0 ≤ 24 * (((orbitWindowCount r de h x : ℕ) : ℝ) + r) * c0 := by positivity
    have n2 : 0 ≤ Formalism.CountingSumsFrames.mStarII (orbitWindowCount r de h x) (r + K) (Formalism.CountingSumsFrames.QII p (goodG' r de h x))
        (Formalism.CountingSumsFrames.cPrII r TT.card n' c0 cpp cStar) 0 := by
      unfold Formalism.CountingSumsFrames.mStarII Formalism.CountingSumsFrames.cPrII Formalism.CountingSumsFrames.omII Formalism.CountingSumsFrames.QII
      positivity
    have q2 : 100 * (r : ℝ) ^ 2 * ((cPrime n' r TT.card c0 cpp cStar : ℕ) : ℝ) ≤
        (sl p F (flatDeg lam0) Y (r + K) jj xx : ℝ) := by
      rw [hcPe]
      have e : (sl p F (flatDeg lam0) Y (r + K) jj xx : ℝ) =
          Formalism.CountingSumsFrames.slII Y (r + K) (Bo p F (flatDeg lam0) jj xx) := rfl
      rw [e]
      linarith
    exact margin_real r _ _ h2 (Nat.cast_nonneg _) q2
end Formalism.MainNotions.Proposition5Numerics
