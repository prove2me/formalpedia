-- Prove2me | Theorems.hex_0c.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseCell_mono_ec48ec7d36d6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseCell_mono_ec48ec7d36d6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:58.35391+00:00
-- url     : https://prove2.me/theorems/0c548283-8b0c-56b1-81b6-c724045ae718
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Cell mono ec48ec7d36d6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Cell mono ec48ec7d36d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Cell mono ec48ec7d36d6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Cell mono ec48ec7d36d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsBaseCell.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsBaseCell.lean#L35-L42

import Mathlib
import Definitions.hex_61.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreLast
import Definitions.hex_0d.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerBis
import Definitions.hex_79.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraBis
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_2b.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellMeetsBaseCell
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
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] [Algebra S Ω]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseCell_mono_ec48ec7d36d6 (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) {J J' : Finset (Fin (N + 1))}
    {I I' : ∀ k, Finset (ι k)} (hJ : J ⊆ J') (hI : ∀ k, I k ⊆ I' k) (k : K) :
    baseCell k₀ e J I k ⊆ baseCell k₀ e J' I' k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«baseCell_mono» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseCell_mono_ec48ec7d36d6
