-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.step_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:18:45.261217+00:00
-- url     : https://prove2.me/submissions/ebda24fe-f37f-4563-9c81-e6a8ba5ea737

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_f6.hex_a2.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_aVar_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
  (c0 : Fin (r + K))
include hx0
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (mo : TV n' (m + 1) →₀ ℕ) (x : TL J nL r) (c : Fin (r + K)) :
    (mo + Finsupp.single (aVar Fr hk nL x0 c0) 1 : TV n' (m + 1) →₀ ℕ) (aVar Fr hk nL x c) =
      mo (aVar Fr hk nL x c) + if (x, c) = (x0, c0) then 1 else 0 := by
  rw [Finsupp.add_apply, Finsupp.single_apply]
  congr 1
  by_cases h : (x, c) = (x0, c0)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [if_pos h, if_pos (by rw [h1, h2])]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (aVar_inj Fr hk nL hx0 h'.symm)
end Formalism.MainNotions.PairMembershipBlocks.Tr
