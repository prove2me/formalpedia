-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.nat_A_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:13:36.001014+00:00
-- url     : https://prove2.me/submissions/83701bc4-afd7-4406-96b1-9d4e9d758876

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply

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
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution {P e t : ℕ} (h : t + 1 < P) (he : e % P = t) : (e + 1) / P = e / P := by
  have h1 := Nat.div_add_mod e P
  have h2 : e + 1 = P * (e / P) + (t + 1) := by omega
  calc (e + 1) / P = (P * (e / P) + (t + 1)) / P := by rw [← h2]
    _ = e / P := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]
end Formalism.MainNotions.PairMembershipBlocks.Tr
