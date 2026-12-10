-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.XX_withTh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:14:39.641157+00:00
-- url     : https://prove2.me/submissions/2c44c389-b189-4537-8347-e66f34146d1b

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_87.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WithThModelLet
import Theorems.hex_62.hex_3e.Thm_Formalism_MainNotions_PairMembershipBlocks_withTh_modelLet
import Theorems.hex_29.hex_f5.Thm_Formalism_MainNotions_PairMembershipBlocks_withTh_trueLet
import Theorems.hex_2e.hex_9a.Thm_Formalism_MainNotions_PairMembershipBlocks_withTh_chainML
import Theorems.hex_d5.hex_1a.Thm_Formalism_MainNotions_PairMembershipBlocks_withTh_TSet
import Theorems.hex_a6.hex_c6.Thm_Formalism_MainNotions_PairMembershipBlocks_withTh_Fdig
import Theorems.hex_5e.hex_5e.Thm_Formalism_MainNotions_TestSideWords_geZ_anti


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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)
    (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ) (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m)
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution [NeZero J] [NeZero r] (hth : ∀ j i, Dt.th j i ≤ th j i)
    (hthL : ∀ j (m : Fin r), m.val + 2 ≤ r → Dt.thL j m ≤ thL j m)
    (F : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) (hF : (withTh Dt th thL h).XX F) : Dt.XX F := by
  obtain ⟨h1, h2, h3⟩ := hF
  refine ⟨h1, fun rho j i => ?_, fun j m hm => ?_⟩
  · have hx := h2 rho j i
    erw [withTh_modelLet, withTh_chainML, withTh_Fdig] at hx
    exact geZ_anti (hth j i) hx
  · have hx := h3 j m hm
    erw [withTh_trueLet, withTh_TSet] at hx
    exact geZ_anti (hthL j m hm) hx
end Formalism.MainNotions.PairMembershipBlocks
