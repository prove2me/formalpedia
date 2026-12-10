-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.proposition5_at_of_three_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:48:45.625314+00:00
-- url     : https://prove2.me/submissions/b8bb2b70-2eff-4261-b4a9-511a9ad9e6db

import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Theorems.hex_30.hex_f6.Thm_Formalism_MainNotions_Proposition5Numerics_value_core
import Theorems.hex_a4.hex_48.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_alg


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
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (C CDn CDm CLa : ℝ) (h0n : 0 ≤ CDn) (h0m : 0 ≤ CDm) (hC : CDn + 3 * CDm ≤ 8 * C)
    (hP : PickStep C CDn CLa) (hM : MembStep C CLa) (hN : NumStep C CDm CLa) :
    Proposition5At C (CDn + 2 * CDm + 1) CLa 26 2 24 60 := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r hpF _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K
    _ _ hk hrk F nb B hD
  have S : UniformizedDVR p O := dvrOfStd hD.1
  obtain ⟨hLg, hκ, hNum⟩ := hN p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K hk F nb B hD
  obtain ⟨_, _, _, _, _, _, _, _, _, hDp, hcS, _⟩ := hD.2.1
  have hcPge : 8 * C * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a) <
      ((cPrime n' r TT.card c0 cpp cStar : ℕ) : ℝ) := by
    have h1 : (cStar : ℝ) ≤ ((cPrime n' r TT.card c0 cpp cStar : ℕ) : ℝ) := by
      have : cStar ≤ cPrime n' r TT.card c0 cpp cStar := by unfold cPrime; omega
      exact_mod_cast this
    have h2 : (8 : ℝ) * ((Dp : ℝ) + 1) ≤ (cStar : ℝ) := by exact_mod_cast hcS
    have h3 : C * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a) ≤ (Dp : ℝ) := by
      calc C * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a)
          = C * (TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a := by ring
        _ ≤ _ := hDp
    linarith
  obtain ⟨large₂, hLgdef⟩ : ∃ large₂ : ℝ, large₂ = (TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a := ⟨_, rfl⟩
  rw [← hLgdef] at hLg hκ hNum hcPge
  have hnn : 0 ≤ (CDn + 2 * CDm) * large₂ := by positivity
  refine ⟨⌈(CDn + 2 * CDm) * large₂⌉₊, ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one hnn
    have h2 : (CDn + 2 * CDm + 1) * (TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a = (CDn + 2 * CDm + 1) * large₂ := by
      rw [hLgdef]; ring
    rw [h2]
    linarith
  intro G _ hdeg hG0 hG1 hMem
  obtain ⟨J, hJ, Dt, dPl, dNo, ka, rho, F2, N0, k0, hT, hB, hXX, hv, hNT, hk0, hval⟩ :=
    hP p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K hk F nb B hD G hdeg hG0 hG1 hMem
  rw [← hLgdef] at hk0
  obtain ⟨n1, n2, n3, n4⟩ := hNum J Dt dPl dNo ka rho hT hB
  refine ⟨J, hJ, Dt, F2, n1, n2, hXX, hv, ?_⟩
  intro Gp R g1 g2 g3 g4 _ g6
  obtain ⟨nq, o, sig, hs, hsum⟩ :=
    hM p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K hk F nb B hD J Dt dPl dNo ka rho N0
      hT hB hNT Gp g1 g2 (fun mo hmo => g4 mo (Finset.mem_union_left _ hmo))
  refine ⟨nq, o, sig, hs, ?_⟩
  rw [hsum]
  have hGint : CoefGe p G 0 := by
    intro mo
    obtain ⟨c, hc⟩ := hG0 mo
    rw [hc]
    exact geQ_alg S _
  have hbig : (CDn + 3 * CDm) * large₂ < ((cPrime n' r TT.card c0 cpp cStar : ℕ) : ℝ) := by
    have : (CDn + 3 * CDm) * large₂ ≤ 8 * C * large₂ := mul_le_mul_of_nonneg_right hC (by linarith)
    linarith
  exact value_core S hk F Dt dPl rho F2 N0 k0 (dT TT lam0) _ CDn CDm large₂ G hdeg hGint hT.1.2.2.2.1 hT.2.1 n2 n3 n4 hκ hbig
    hNT.1 hk0 hval Gp R g1 g3 g4 g6
end Formalism.MainNotions.Proposition5Numerics
