-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.thLe_ka
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T10:48:51.49733+00:00
-- url     : https://prove2.me/submissions/6fe7aea1-0aa1-40f3-a6a9-19a47994e5b1

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
import Theorems.hex_ce.hex_12.Thm_Formalism_MainNotions_PairMembershipBlocks_thStar_le
import Theorems.hex_8b.hex_b4.Thm_Formalism_MainNotions_PairMembershipBlocks_touch_cost_nonneg
import Theorems.hex_d0.hex_69.Thm_Formalism_MainNotions_PairMembershipBlocks_inN_le_cost
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key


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
variable {n' r : ℕ} [NeZero n'] [NeZero r] (Fr : Frames n' r) (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (mS : ℕ)
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J] (K : ℕ) [NeZero K]
  (Dt : SignedChainData p O r J)
variable {Fr p deg Y k mS K Dt}
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (hB : Base Fr p Dt) {x0 : TL J Dt.nL r} (hG : TouchAt Fr Dt x0) {sc sL : ℝ} {loss : ℤ → ℕ → ℝ}
    {ka ka1 : ZMod J → ℕ → Fin K → ℤ} {th : ∀ j, Fin (Dt.nch j) → ℝ} {thL : ZMod J → Fin r → ℝ}
    (hT : ThLe Fr p deg Y k mS K sc sL (fun jz u => loss jz u + cost1 Fr (posOf n' (posTL Fr x0)) jz u) Dt ka th thL)
    (hka : ∀ j u, ka j u 0 ≤ ka1 j u 0 + inN Dt.nL x0 j u) :
    ThLe Fr p deg Y k mS K sc sL loss Dt ka1 th thL := by
  have hr : 0 < r := NeZero.pos r
  have key : ∀ (j : ZMod J) (u : ℕ), u < Dt.nL j + r →
      thStar Fr p deg Y k mS Dt.nL K ka j u ≤
        thStar Fr p deg Y k mS Dt.nL K ka1 j u + cost1 Fr (posOf n' (posTL Fr x0)) (segZ j) u := by
    intro j u hu
    apply thStar_le _ _ _ _ _ _ _ _ _ _ _ _ _ (touch_cost_nonneg _ _ _ _)
    · have h1 : ((ka j (u + 1) 0 : ℤ) : ℝ) ≤ ((ka1 j (u + 1) 0 + inN Dt.nL x0 j (u + 1) : ℤ) : ℝ) := by
        exact_mod_cast hka j (u + 1)
      have h2 := inN_le_cost hG j u (u + 1) hu le_rfl
      push_cast at h1
      linarith
    · have h1 : ((ka j (u - 1) 0 : ℤ) : ℝ) ≤ ((ka1 j (u - 1) 0 + inN Dt.nL x0 j (u - 1) : ℤ) : ℝ) := by
        exact_mod_cast hka j (u - 1)
      have h2 := inN_le_cost hG j u (u - 1) hu (by omega)
      push_cast at h1
      linarith
  refine ⟨fun j i => ?_, fun j mm hm => ?_⟩
  · have hi : i.val < Dt.nL j + r := by
      have := i.isLt
      have := hB.2.2.2.2.1 j
      omega
    have := hT.1 j i
    have := key j i.val hi
    linarith
  · have := hT.2 j mm hm
    have := key j (Dt.nL j + (r - 1 - mm.val)) (by omega)
    linarith
end Formalism.MainNotions.PairMembershipBlocks
