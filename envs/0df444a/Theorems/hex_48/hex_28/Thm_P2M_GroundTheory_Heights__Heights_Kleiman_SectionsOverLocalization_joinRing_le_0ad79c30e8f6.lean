-- Prove2me | Theorems.hex_48.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_joinRing_le_0ad79c30e8f6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_joinRing_le_0ad79c30e8f6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:48.585128+00:00
-- url     : https://prove2.me/theorems/4828d306-95f5-5ecb-9afc-3bf5496a204a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization join Ring le 0ad79c30e8f6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization join Ring le 0ad79c30e8f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization join Ring le 0ad79c30e8f6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization join Ring le 0ad79c30e8f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L388-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L388-L395

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_joinRing_le_0ad79c30e8f6 (s : Fin m → Ω) (i' : Fin (N' + 1)) (i : Fin (N + 1)) (j : Fin m) (T : Subalgebra S Ω)
    (h1 : ∀ a, x' a / x' i' ∈ T) (h2 : ∀ a, x a / x i ∈ T) (h3 : ∀ b, s b / s j ∈ T) :
    joinRing S x' x s i' i j ≤ T := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«joinRing_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_joinRing_le_0ad79c30e8f6
