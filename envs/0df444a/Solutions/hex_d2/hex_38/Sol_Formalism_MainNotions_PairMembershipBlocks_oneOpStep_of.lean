-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.oneOpStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:48:06.805494+00:00
-- url     : https://prove2.me/submissions/592ce778-e3e9-4b07-aaec-9d6289ffabc6

import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
import Definitions.hex_d7.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestOneOpOf
import Theorems.hex_00.hex_e0.Thm_Formalism_MainNotions_PairMembershipBlocks_derLev
import Theorems.hex_9d.hex_03.Thm_Formalism_MainNotions_PairMembershipBlocks_mulLev
import Theorems.hex_6a.hex_26.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_charZero
import Theorems.hex_c0.hex_15.Thm_Formalism_MainNotions_PairMembershipBlocks_memAtLe_iff
import Theorems.hex_0a.hex_5a.Thm_Formalism_MainNotions_PairMembershipBlocks_opCost_eq
import Theorems.hex_ac.hex_af.Thm_Formalism_MainNotions_flipOneThree_admissible_dvr_of_unramified_quadratic_setting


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : OpSteps) (C CLa : ℝ) : OneOpStep C CLa := by
  obtain ⟨hDP, hDN, hMP, hMN, hPD, hPE, hPM, hNO, hGT, hGU⟩ := h
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h' x lam0 aT bT a Y cpp c0 Dp cStar K _ _ hk hrk
    F nb B hD loss Fp hFp s hs a' b'
  have hSet := hD.1
  have hG1 : AdmissibleDVR p n' O := Formalism.MainNotions.flipOneThree.admissible_dvr_of_unramified_quadratic_setting hSet
  have hK : CharZero (KK O) := Formalism.MainNotions.G.GLWeightTheory.dvr_fraction_field_charZero (dvrOfStd hSet) hG1.prime
  have hFO := hD.2.2.1
  have hV := hFO.2.1
  have hs' : s ∈ F.TT := by rw [hFO.1]; exact hs
  rw [memAtLe_iff] at hFp ⊢
  intro J _ Dt hB
  obtain ⟨x0, hx0, huq⟩ := hGT F L₁ _ hV Dt.nL hB.1 hB.2.1 s hs'
  subst hx0
  have hG : TouchAt F Dt x0 := hGU F L₁ _ hV Dt.nL hB.1 hB.2.1 x0
  have h1 := derLev D p O hk F (flatDeg lam0) Y _ _ _ Dt hDP hDN hPD hPE hNO (dvrOfStd hSet) hG1 hB x0 huq hG 0 (1 / 8)
    loss Fp (hFp J Dt hB) b'
  have h2 := mulLev D p O hk F (flatDeg lam0) Y _ _ _ Dt hMP hMN hPM hNO (dvrOfStd hSet) hG1 hB x0 huq hG 0 (1 / 8)
    _ _ h1 a'
  have e : (fun jz u => loss jz u + opCost F (posOf n' (posTL F x0)) jz u) =
      fun jz u => loss jz u + cost1 F (posOf n' (posTL F x0)) jz u + cost1 F (posOf n' (posTL F x0)) jz u := by
    funext jz u
    rw [opCost_eq]
    ring
  rw [e]
  exact h2
end Formalism.MainNotions.PairMembershipBlocks
