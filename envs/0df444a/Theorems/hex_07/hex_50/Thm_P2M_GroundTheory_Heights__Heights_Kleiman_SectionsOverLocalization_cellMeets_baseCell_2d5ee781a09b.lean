-- Prove2me | Theorems.hex_07.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_baseCell_2d5ee781a09b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_baseCell_2d5ee781a09b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:03.392849+00:00
-- url     : https://prove2.me/theorems/07500786-818e-5de0-be32-310e9f1917d7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Meets base Cell 2d5ee781a09b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Meets base Cell 2d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Meets base Cell 2d5ee781a09b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Meets base Cell 2d5ee781a09b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsBaseCell.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsBaseCell.lean#L44-L56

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_baseCell_2d5ee781a09b (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
    (J : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) {I : ∀ k, Finset (ι k)} (hI : CellMeets y I) :
    CellMeets y (baseCell k₀ e J.1 I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«cellMeets_baseCell» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_baseCell_2d5ee781a09b
