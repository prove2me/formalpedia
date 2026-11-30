-- Prove2me | Theorems.hex_20.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventually_shift_iff_bd58be7afc6c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventually_shift_iff_bd58be7afc6c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:40.459271+00:00
-- url     : https://prove2.me/theorems/20a2b6df-cf5f-5ff7-a67a-67eca8eaaaf7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eventually shift iff bd58be7afc6c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eve
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eventually shift iff bd58be7afc6c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eventually shift iff bd58be7afc6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L284-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L284-L315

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
variable {K : Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventually_shift_iff_bd58be7afc6c (f : (K → ℤ) → ℤ) (c : ℤ) :
    (∀ᶠ D in atTop, f (shiftDeg D) = c) ↔ ∀ᶠ m in atTop, f m = c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«eventually_shift_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventually_shift_iff_bd58be7afc6c
