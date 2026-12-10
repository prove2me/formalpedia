-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.updD_normE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:07:18.932491+00:00
-- url     : https://prove2.me/submissions/b8b6a23b-364b-4dc5-8ef2-96a35fe4854f

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
import Theorems.hex_84.hex_e1.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_trueLet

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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
variable (Dt : SignedChainData p O r J) (d : TL J Dt.nL r → ℕ)
    (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ) (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m)
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (K : ℕ) [NeZero K] [NeZero J] : normE p K (updD Dt d th thL h) = normE p K Dt := by
  unfold normE
  rw [updD_trueLet]
  rfl
end Formalism.MainNotions.PairMembershipBlocks
