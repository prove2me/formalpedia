-- Prove2me | Theorems.hex_21.hex_78.Thm_Formalism_MainNotions_LetterSubstitution_planeCoeff_sum
-- name    : Formalism.MainNotions.LetterSubstitution.planeCoeff_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T04:50:54.2565+00:00
-- url     : https://prove2.me/theorems/2178cbb7-da5f-53a0-b40e-0afe7edcc923
-- title:
--   Letter Substitution: plane Coeff sum
-- statement:
--   The Letter Substitution construction uses the plane Coeff sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L83-L87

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

theorem Formalism.MainNotions.LetterSubstitution.planeCoeff_sum {κ : Type} (S : Finset κ) (f : κ → MvPolynomial σ (MvPolynomial τ Kf)) (nu : τ →₀ ℕ) :
    planeCoeff nu (∑ k ∈ S, f k) = ∑ k ∈ S, planeCoeff nu (f k) := by sorry
