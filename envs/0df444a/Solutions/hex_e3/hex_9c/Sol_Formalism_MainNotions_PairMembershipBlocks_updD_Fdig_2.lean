-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.updD_Fdig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:06:51.793707+00:00
-- url     : https://prove2.me/submissions/65ed660b-57c0-474b-9416-7a21ac3327ea

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
import Theorems.hex_c9.hex_8f.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_digOK
import Theorems.hex_eb.hex_f8.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_liftVar
import Theorems.hex_95.hex_95.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_liftExp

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
theorem _root_.solution (rho F) : (updD Dt d th thL h).Fdig rho F = Dt.Fdig rho F := by
  unfold SignedChainData.Fdig
  rw [updD_digOK, updD_liftVar, updD_liftExp]
  rfl
end Formalism.MainNotions.PairMembershipBlocks
