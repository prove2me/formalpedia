-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.slope_bounds_on_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:17:49.929514+00:00
-- url     : https://prove2.me/submissions/4844c9ce-c723-4a6a-b43a-863091e4ba1a

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_46.hex_4b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_slope_bounds_alt
import Theorems.hex_9b.hex_35.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_level_degree_ge_ratio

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
theorem _root_.solution : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n' r : ℕ) [NeZero n'] (p : ℕ) (Fr : Frames n' r) (k L₁ N₁ G' : ℕ) (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ)
      (c0 c'' cStar : ℕ) (Dd : ℝ), 13 ≤ p → 2 ≤ r → Fr.Valid L₁ N₁ →
      Formalism.MainNotions.SourceCleaning.HypII C (C + 1) C p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd → TwistBound p Fr (p ^ G') →
      1 ≤ (Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a →
      r ≤ N₁ → 1 ≤ L₁ → L₁ ≤ G' → Fr.J * r ≤ Fr.TT.card →
      ∀ j x : ℤ, x ∈ Fr.letters j → ¬ Fr.IsW j x →
        (mStar p Fr k N₁ (p ^ G') (cPrime n' r Fr.TT.card c0 c'' cStar) : ℝ) ≤ (sl p Fr deg Y k j x : ℝ) ∧
          (sl p Fr deg Y k j x : ℝ) ≤ Bo p Fr deg j x / 100 := by
  obtain ⟨C, hC, H⟩ := slope_bounds_alt
  refine ⟨C, hC, ?_⟩
  intro n' r _ p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd hp hr hV hII hT hX h1 h2 h3 h7 j x hx hW
  exact H n' r p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd hp hr hII hT hX h1 h2 h3 hV.1 h7 j x
    (level_degree_ge_ratio _ _ _ p (by omega) Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd hV (by omega) hII j x hx hW)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
