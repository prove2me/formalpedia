-- Prove2me | Theorems.hex_0c.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_colon_X_024966f16e0b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_colon_X_024966f16e0b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:00:25.663694+00:00
-- url     : https://prove2.me/theorems/0cd24f2a-704c-5392-af83-f42520f2c35b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper colon X 024966f16e0b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper colon X 024966f16e0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper colon X 024966f16e0b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper colon X 024966f16e0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SnapperComponentMulX.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SnapperComponentMulX.lean#L41-L46

import Mathlib
import Definitions.hex_a0.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreFurther
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
import Definitions.hex_de.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestBis
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_a2.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperComponentMulX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart CechC)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
omit [LinearOrder K] [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_colon_X_024966f16e0b [DecidableEq K] {J : Ideal (MvPolynomial (Σ k, ι k) F)} (hJ : NumbersDVR.IsMultiHomogIdeal J)
    (v : Σ k, ι k) : NumbersDVR.IsMultiHomogIdeal (J.colon (Ideal.span {(X v : MvPolynomial (Σ k, ι k) F)})) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«snapper_colon_X» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_colon_X_024966f16e0b
