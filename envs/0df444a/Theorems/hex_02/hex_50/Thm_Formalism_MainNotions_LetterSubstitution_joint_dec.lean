-- Prove2me | Theorems.hex_02.hex_50.Thm_Formalism_MainNotions_LetterSubstitution_joint_dec
-- name    : Formalism.MainNotions.LetterSubstitution.joint_dec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T04:50:55.090206+00:00
-- url     : https://prove2.me/theorems/0250c978-e4ac-533a-b60c-9428dfceeec1
-- title:
--   Letter Substitution: joint dec
-- statement:
--   The Letter Substitution construction uses the joint dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L258-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L258-L310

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)

theorem Formalism.MainNotions.LetterSubstitution.joint_dec (hee : ∀ i mu, IsIsoProj (E i) mu (ee i mu))
    (hcomm : ∀ i i' mu mu', ee i mu * ee i' mu' = ee i' mu' * ee i mu)
    (hdec : ∀ i (G : V), ∃ T : Finset (Fin n → ℤ), G = ∑ mu ∈ T, ee i mu G ∧ ∀ mu, ee i mu G ∈ isoSub (E i) mu)
    (y : V) : ∃ S : Finset (ι → Fin n → ℤ), ∀ S', S ⊆ S' → y = ∑ ka ∈ S', jointE ee ka y := by sorry
