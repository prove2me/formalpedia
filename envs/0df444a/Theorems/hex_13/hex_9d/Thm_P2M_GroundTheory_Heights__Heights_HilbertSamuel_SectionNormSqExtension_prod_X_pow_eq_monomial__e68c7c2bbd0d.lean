-- Prove2me | Theorems.hex_13.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_X_pow_eq_monomial__e68c7c2bbd0d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_X_pow_eq_monomial__e68c7c2bbd0d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:19.602588+00:00
-- url     : https://prove2.me/theorems/139dfd9f-2c42-5133-bcd7-a7bdd27f07ff
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension prod X pow eq monomial  e68c7c2bbd0d: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension prod X p
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension prod X pow eq monomial  e68c7c2bbd0d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension prod X pow eq monomial  e68c7c2bbd0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/ExistsFormOfMemChartRingZ.lean#L402-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/ExistsFormOfMemChartRingZ.lean#L402-L410

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_X_pow_eq_monomial__e68c7c2bbd0d (δ : K → ℕ) :
    (∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ δ k) = monomial (Finsupp.equivFunOnFinite.symm δ) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«prod_X_pow_eq_monomial'» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_X_pow_eq_monomial__e68c7c2bbd0d
