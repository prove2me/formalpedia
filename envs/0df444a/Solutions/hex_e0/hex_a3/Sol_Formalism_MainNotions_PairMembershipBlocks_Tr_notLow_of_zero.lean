-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.notLow_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:13:04.446664+00:00
-- url     : https://prove2.me/submissions/979b631e-49c7-4c21-9eac-1f03fc0646c9

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_91.hex_7b.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_inLow_iff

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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
  {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (c0 : Fin (r + K)) (rho : TL J nL r × Fin (r + K) → ℕ) (mo : TV n' (m + 1) →₀ ℕ)
    (h0 : mo (aVar Fr hk nL x0 c0) = 0) :
    ¬ InLow Fr p hk nL (Function.update rho (x0, c0) (rho (x0, c0) + 1)) mo := by
  intro hL
  have h1 := (inLow_iff Fr p hk nL _ mo).1 hL x0 c0
  rw [Function.update_self, h0, Nat.zero_mod] at h1
  omega
end Formalism.MainNotions.PairMembershipBlocks.Tr
