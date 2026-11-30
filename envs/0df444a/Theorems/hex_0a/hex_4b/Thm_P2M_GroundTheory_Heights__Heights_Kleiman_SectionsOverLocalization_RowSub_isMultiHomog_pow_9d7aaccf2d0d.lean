-- Prove2me | Theorems.hex_0a.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_pow_9d7aaccf2d0d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_pow_9d7aaccf2d0d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:56:03.773353+00:00
-- url     : https://prove2.me/theorems/0a4b417b-b811-553e-acda-6f4a06ef7b11
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog pow 9d7aaccf2d0d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog pow 9d7aaccf2d0d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog pow 9d7aaccf2d0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L50-L56

import Mathlib
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_f5.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsFormOfMemChartRingOver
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
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_pow_9d7aaccf2d0d {f : MRingOver S ι} {a : K → ℕ} (hf : IsMultiHomog f a) (n : ℕ) :
    IsMultiHomog (f ^ n) (n • a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowSub».«isMultiHomog_pow» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_pow_9d7aaccf2d0d
