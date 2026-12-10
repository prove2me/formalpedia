-- Prove2me | solution 1 for Formalism.MainNotions.LetterSubstitution.support_sub_nuSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:18.741918+00:00
-- url     : https://prove2.me/submissions/34e39220-405a-4907-a56a-749eb28905c1

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_fd.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_MaxTwistDegreePderivLeAddOne
import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet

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
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]
namespace Formalism.MainNotions.LetterSubstitution
theorem _root_.solution (F : MvPolynomial σ (MvPolynomial τ Kf)) (mo : σ →₀ ℕ) :
    (F.coeff mo).support ⊆ nuSet F := by
  intro nu h
  unfold nuSet
  rw [Finset.mem_biUnion]
  refine ⟨mo, ?_, h⟩
  rw [MvPolynomial.mem_support_iff]
  intro h0
  rw [h0, MvPolynomial.support_zero] at h
  exact Finset.notMem_empty _ h
end Formalism.MainNotions.LetterSubstitution
