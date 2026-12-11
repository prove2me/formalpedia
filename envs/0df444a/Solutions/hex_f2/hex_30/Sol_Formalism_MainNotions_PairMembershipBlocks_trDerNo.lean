-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.trDerNo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:35.534356+00:00
-- url     : https://prove2.me/submissions/e8d2b599-14dd-4865-bc89-ffc4f15b9acb

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_11.hex_ee.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_noVar_eq
import Theorems.hex_69.hex_d6.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_levImg_empty
import Theorems.hex_e8.hex_87.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_der_A_no
import Theorems.hex_04.hex_6d.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_der_B_no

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
namespace _root_.Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution : TrDerNo := by
  intro p _ n' r K m _ O _ _ hk Fr J _ nL x0 hx0 b rho dPl dNo F
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [noVar_eq]
  rcases lt_trichotomy (rho (x0, Fin.natAdd r b) + 1) (lowP Fr p x0) with h | h | h
  · refine ⟨((rho (x0, Fin.natAdd r b) + 1 : ℕ) : KK O), ((lowP Fr p x0 : ℕ) : KK O), 0,
      Function.update rho (x0, Fin.natAdd r b) (rho (x0, Fin.natAdd r b) + 1), rho, ?_⟩
    rw [der_A_no Fr p hk nL hx0 b rho dPl dNo h F, zero_smul, add_zero]
  · refine ⟨0, 0, ((lowP Fr p x0 : ℕ) : KK O), rho, Function.update rho (x0, Fin.natAdd r b) 0, ?_⟩
    rw [der_B_no Fr p hk nL hx0 b rho dPl dNo h F, zero_smul, zero_smul, zero_add, zero_add]
  · refine ⟨0, 0, 0, rho, rho, ?_⟩
    rw [levImg_empty Fr p hk nL hp rho dPl dNo x0 (Fin.natAdd r b) (by omega), zero_smul, zero_smul, zero_smul, add_zero,
      add_zero]
end _root_.Formalism.MainNotions.PairMembershipBlocks
end Formalism.MainNotions.PairMembershipBlocks.Tr
