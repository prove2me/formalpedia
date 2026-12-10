-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.XX_withTh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:17:06.213063+00:00
-- url     : https://prove2.me/submissions/bedb5eb3-fda9-42f0-99d7-ee110791c517

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_87.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WithThModelLet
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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)
    (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ) (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m)

theorem solution [NeZero J] [NeZero r] (hth : ∀ j i, Dt.th j i ≤ th j i)
    (hthL : ∀ j (m : Fin r), m.val + 2 ≤ r → Dt.thL j m ≤ thL j m)
    (F : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) (hF : (withTh Dt th thL h).XX F) : Dt.XX F := by
  have eT : (withTh Dt th thL h).trueLet = Dt.trueLet := by
    unfold SignedChainData.trueLet; congr 1; funext x; rcases x with ⟨j, l | m⟩ <;> rfl
  have eM : (withTh Dt th thL h).modelLet = Dt.modelLet := by
    unfold SignedChainData.modelLet; congr 1; funext x; cases x <;> rfl
  have eC : ∀ j i, (withTh Dt th thL h).chainML j i = Dt.chainML j i := by
    intro j i
    have h1 : (withTh Dt th thL h).levToML j = Dt.levToML j := by
      funext v; rcases v with l | m <;> rfl
    unfold SignedChainData.chainML; rw [h1]; rfl
  have eF : ∀ rho G, (withTh Dt th thL h).Fdig rho G = Dt.Fdig rho G := by
    intro rho G
    have h1 : (withTh Dt th thL h).liftVar = Dt.liftVar := by
      funext v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
    have h2 : (withTh Dt th thL h).liftExp = Dt.liftExp := by
      funext mo v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
    unfold SignedChainData.Fdig
    rw [h1, h2]
    rfl
  have mono : ∀ (x : WithTop ℤ) (a b : ℝ), a ≤ b → geZ x b → geZ x a :=
    fun x a b hab hb k hk => le_trans hab (hb k hk)
  obtain ⟨k1, k2, k3⟩ := hF
  refine ⟨k1, fun rho j i => ?_, fun j m hm => ?_⟩
  · refine mono _ _ _ (hth j i) ?_
    rw [← eM, ← eC j i, ← eF rho F]
    exact k2 rho j i
  · refine mono _ _ _ (hthL j m hm) ?_
    rw [← eT]
    exact k3 j m hm

