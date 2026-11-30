-- Prove2me | Theorems.hex_46.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_mul_5b296dc49f19
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_mul_5b296dc49f19
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:56:03.749131+00:00
-- url     : https://prove2.me/theorems/464a85a1-8d21-5a65-8450-5bb85e2ae08b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog mul 5b296dc49f19: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog mul 5b296dc49f19 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog mul 5b296dc49f19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L15-L20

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_mul_5b296dc49f19 {f g : MRingOver S ι} {a b : K → ℕ} (hf : IsMultiHomog f a)
    (hg : IsMultiHomog g b) : IsMultiHomog (f * g) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowSub».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_mul_5b296dc49f19
