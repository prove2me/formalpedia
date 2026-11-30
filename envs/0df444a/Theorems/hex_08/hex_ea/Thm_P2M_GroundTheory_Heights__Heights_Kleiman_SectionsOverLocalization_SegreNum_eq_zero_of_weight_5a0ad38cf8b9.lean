-- Prove2me | Theorems.hex_08.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eq_zero_of_weight_5a0ad38cf8b9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eq_zero_of_weight_5a0ad38cf8b9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:43:00.595582+00:00
-- url     : https://prove2.me/theorems/08ea5b52-0621-59c4-8e61-b78d42028a90
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eq zero of weight 5a0ad38cf8b9: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eq zer
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eq zero of weight 5a0ad38cf8b9 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eq zero of weight 5a0ad38cf8b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L29-L35

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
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
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eq_zero_of_weight_5a0ad38cf8b9 {a : (Σ k, ι k) →₀ ℕ} (h : Finsupp.weight (NumbersDVR.blockWeight ι) a = 0) :
    a = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«eq_zero_of_weight» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eq_zero_of_weight_5a0ad38cf8b9
