-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.no_der_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:14:15.667481+00:00
-- url     : https://prove2.me/submissions/71c39d32-dfd3-4524-83d0-25e2a66b1ae5

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_cd.hex_16.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_pderiv_mon_zero
import Theorems.hex_eb.hex_9d.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_oneT_monomial
import Theorems.hex_78.hex_58.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_double_monomial_apply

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
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution {σ τ Kf : Type} [Field Kf] (a : σ →₀ ℕ) (b : τ →₀ ℕ) (c : Kf) (i : τ) (h : b i = 0) :
    oneT (derN i) (mono2 a b c) = 0 := by
  rw [double_monomial_apply, oneT_monomial]
  have : derN i (monomial b c) = 0 := pderiv_mon_zero i b c h
  rw [this, map_zero]
end Formalism.MainNotions.PairMembershipBlocks.Tr
