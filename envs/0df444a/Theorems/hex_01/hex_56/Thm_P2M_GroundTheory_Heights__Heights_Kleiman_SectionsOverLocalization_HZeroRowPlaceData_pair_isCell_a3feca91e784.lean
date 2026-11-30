-- Prove2me | Theorems.hex_01.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_pair_isCell_a3feca91e784
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_pair_isCell_a3feca91e784
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:29.991362+00:00
-- url     : https://prove2.me/theorems/0156995a-f391-572b-ac32-cd1b1ec813f0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row Place Data pair is Cell a3feca91e784: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row Place Data pair is Cell a3feca91e784 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row Place Data pair is Cell a3feca91e784 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/DegreeOneCellEqChartUpdate.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/DegreeOneCellEqChartUpdate.lean#L73-L85

import Mathlib
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_5b.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPartBis
import Definitions.hex_52.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegreeOneCellEqChartUpdate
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc cechZc mIdealOver
  chartRingOver quotPart secOver GlobalSectionsComparisonStatement)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_pair_isCell_a3feca91e784 (c : ∀ k, ι k) (k : K) (b : ι k) (hb : c k ≠ b) :
    (∀ l, (Function.update (chart c) k {c k, b} l).Nonempty) ∧
      ∑ l, ((Function.update (chart c) k {c k, b} l).card - 1) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«HZeroRowPlaceData».«pair_isCell» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_pair_isCell_a3feca91e784
