-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.restWord_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:07:18.828569+00:00
-- url     : https://prove2.me/submissions/5ae22b82-24e0-45de-be23-e56e72813a55

import Definitions.hex_55.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemAtDZeroIff
import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Theorems.hex_bc.hex_ca.Thm_Formalism_MainNotions_TestSideWords_restWordStep_of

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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hLe : RestLeOfG) (h1 : RestOneOp D CLa Ck Crk Cdeg)
    (hB : RestWordBound D CLa Ck Crk Cdeg) : RestWord D CLa Ck Crk Cdeg := by
  intro hA
  obtain ⟨C₁, p1, h1'⟩ := h1 hA
  obtain ⟨C₂, _, hB'⟩ := hB hA
  refine ⟨max C₁ C₂, lt_max_of_lt_left p1, fun C hC => ?_⟩
  exact restWordStep_of C CLa hLe (h1' C (le_trans (le_max_left _ _) hC)) (hB' C (le_trans (le_max_right _ _) hC))
end Formalism.MainNotions.TestSideWords
