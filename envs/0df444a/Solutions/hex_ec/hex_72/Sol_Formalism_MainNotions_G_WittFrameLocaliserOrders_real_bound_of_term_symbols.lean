-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.real_bound_of_term_symbols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:44:32.600751+00:00
-- url     : https://prove2.me/submissions/c9c2d4e1-bdde-4445-b0fe-43b0adb8cd29

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_10.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_zero
import Theorems.hex_87.hex_57.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_sub
import Theorems.hex_86.hex_99.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inA_iff_inWj0
import Theorems.hex_69.hex_93.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_multideg_unique
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa CD Csz : ℝ) (h4 : Conclusion4 D) (h : SymbolRealisabilityRemaining D CLa CD Csz) :
    Conclusion6 D CLa CD Csz := by
  intro p n' r K _ _ _ _ O _ _ _ _ S hO hH Fr L₁ N₁ G' hV hT deg a Y c0 c'' cStar Dd hII c' g hg n obd xi dd hxi hdd
    mon hmon hmonT o ho
  obtain ⟨d, m, τ, hτ, hd, hcl⟩ := h p n' r K O S hO hH Fr L₁ N₁ G' hV hT deg a Y c0 c'' cStar Dd hII g hg n obd xi dd
    hxi hdd mon hmon hmonT o ho
  obtain ⟨F, hFA, hFT, hFd, hFw, hFo⟩ := h4 p n' r (r + K) O S hO hH Fr L₁ N₁ hV (p ^ G') hT g hg c' o d m τ hτ
  by_cases h0 : MvPolynomial.map (algebraMap O (KK O)) (monPh O K p Fr mon xi) = 0
  · refine ⟨0, (inA_iff_inWj0 (w := S.w) _).2 (inWj_zero 0), fun d' _ => Submodule.zero_mem _, ?_, ?_⟩
    · rw [h0, map_zero, mul_zero, sub_zero]; exact inWj_zero _
    · intro g' _ _
      show InWj S.w (subst p n' O S.w n' r g' 0) (o + c')
      rw [map_zero]; exact inWj_zero _
  · refine ⟨F, hFA, fun d' hd' => ?_, ?_, hFo⟩
    · rw [multideg_unique h0 hd hd']; exact hFd
    · have := inWj_sub hFw hcl
      have he : subst p n' O S.w n' r g F -
          C (algebraMap O (KK O) (S.w ^ o)) * MvPolynomial.map (algebraMap O (KK O)) (monPh O K p Fr mon xi) =
          (subst p n' O S.w n' r g F - ∑ i, (τ i).sym p n' S.w Fr hH.2.2.1 g c' ((2 * p ^ G' + 3) * c') c') -
          (C (algebraMap O (KK O) (S.w ^ o)) * MvPolynomial.map (algebraMap O (KK O)) (monPh O K p Fr mon xi) -
            ∑ i, (τ i).sym p n' S.w Fr hH.2.2.1 g c' ((2 * p ^ G' + 3) * c') c') := by ring
      rw [he]; exact this
end Formalism.MainNotions.G.WittFrameLocaliserOrders
