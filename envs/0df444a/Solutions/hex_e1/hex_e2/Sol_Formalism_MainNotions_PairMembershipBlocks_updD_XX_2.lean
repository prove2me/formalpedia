-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.updD_XX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:27.937994+00:00
-- url     : https://prove2.me/submissions/7bc97404-45f9-40cd-8a11-868fb6f413a2

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
import Theorems.hex_9d.hex_78.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_modelLet
import Theorems.hex_84.hex_e1.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_trueLet
import Theorems.hex_2b.hex_a2.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_chainML
import Theorems.hex_27.hex_04.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_TSet
import Theorems.hex_e3.hex_9c.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_Fdig
import Theorems.hex_71.hex_aa.Thm_P2M_Formalism_MainNotions_PairMembershipBlocks_valS_congr3__5a55febfad62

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
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (Dt : SignedChainData p O r J) (d : TL J Dt.nL r → ℕ) (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ)
    (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m) (F : MvPolynomial (TL J Dt.nL r × Fin r) (KK O))
    (hF : (updD Dt d th thL h).XX F) : XXg Dt d th thL F := by
  obtain ⟨h1, h2, h3⟩ := hF
  refine ⟨h1, fun rho j i => ?_, fun j m hm => ?_⟩
  · have e : valS Dt.modelLet (Dt.chainML j i) (Dt.Fdig rho F) =
        valS (updD Dt d th thL h).modelLet ((updD Dt d th thL h).chainML j i) ((updD Dt d th thL h).Fdig rho F) :=
      valS_congr3' (updD_modelLet Dt d th thL h).symm (updD_chainML Dt d th thL h j i).symm
        (updD_Fdig Dt d th thL h rho F).symm
    rw [e]
    exact h2 rho j i
  · have e : valS Dt.trueLet (Dt.TSet j m) F =
        valS (updD Dt d th thL h).trueLet ((updD Dt d th thL h).TSet j m) F :=
      valS_congr3' (updD_trueLet Dt d th thL h).symm (updD_TSet Dt d th thL h j m).symm rfl
    rw [e]
    exact h3 j m hm
end Formalism.MainNotions.PairMembershipBlocks
