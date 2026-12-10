-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.updD_XX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:16:02.179004+00:00
-- url     : https://prove2.me/submissions/841043f9-e12c-4394-b845-61498e41bd51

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
variable [NeZero J] [NeZero r]

theorem solution (Dt : SignedChainData p O r J) (d : TL J Dt.nL r → ℕ) (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ)
    (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m) (F : MvPolynomial (TL J Dt.nL r × Fin r) (KK O))
    (hF : (updD Dt d th thL h).XX F) : XXg Dt d th thL F := by
  have eT : (updD Dt d th thL h).trueLet = Dt.trueLet := by
    unfold SignedChainData.trueLet; congr 1; funext x; rcases x with ⟨j, l | m⟩ <;> rfl
  have eM : (updD Dt d th thL h).modelLet = Dt.modelLet := by
    unfold SignedChainData.modelLet; congr 1; funext x; cases x <;> rfl
  have eC : ∀ j i, (updD Dt d th thL h).chainML j i = Dt.chainML j i := by
    intro j i
    have h1 : (updD Dt d th thL h).levToML j = Dt.levToML j := by
      funext v; rcases v with l | m <;> rfl
    unfold SignedChainData.chainML; rw [h1]; rfl
  have eF : ∀ rho G, (updD Dt d th thL h).Fdig rho G = Dt.Fdig rho G := by
    intro rho G
    have h1 : (updD Dt d th thL h).liftVar = Dt.liftVar := by
      funext v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
    have h2 : (updD Dt d th thL h).liftExp = Dt.liftExp := by
      funext mo v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
    unfold SignedChainData.Fdig
    rw [h1, h2]
    rfl
  obtain ⟨k1, k2, k3⟩ := hF
  refine ⟨k1, fun rho j i => ?_, fun j m hm => ?_⟩
  · show geZ (valS Dt.modelLet (Dt.chainML j i) (Dt.Fdig rho F)) (th j i)
    rw [← eM, ← eC j i, ← eF rho F]
    exact k2 rho j i
  · have := k3 j m hm
    rw [eT] at this
    exact this

