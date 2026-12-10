-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.pderiv_mon_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T06:07:13.388292+00:00
-- url     : https://prove2.me/submissions/116a7fba-178a-4ecd-a396-cb9cc50e4acf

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
variable {σ R : Type*} [CommSemiring R]
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (i : σ) (s : σ →₀ ℕ) (q : R) (h : s i = 0) : pderiv i (monomial s q) = 0 := by
  rw [pderiv_monomial, h, Nat.cast_zero, mul_zero, map_zero]
end Formalism.MainNotions.PairMembershipBlocks.Tr
