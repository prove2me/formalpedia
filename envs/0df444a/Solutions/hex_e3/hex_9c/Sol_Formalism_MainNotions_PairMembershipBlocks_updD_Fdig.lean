-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.updD_Fdig
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T00:31:53.64881+00:00
-- url     : https://prove2.me/submissions/8f40cf0f-5acc-44e3-a6bd-6a8f7a22043f

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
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
theorem solution (rho F) : (updD Dt d th thL h).Fdig rho F = Dt.Fdig rho F := by
  have h1 : (updD Dt d th thL h).liftVar = Dt.liftVar := by
    funext v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
  have h2 : (updD Dt d th thL h).liftExp = Dt.liftExp := by
    funext mo v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
  unfold SignedChainData.Fdig
  rw [h1, h2]
  rfl

