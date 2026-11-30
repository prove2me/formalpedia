-- Prove2me | Theorems.hex_2d.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_of_subset_f52175062246
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_of_subset_f52175062246
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:01:34.331396+00:00
-- url     : https://prove2.me/theorems/2d3cbc79-8bd8-557c-98bc-b9126576f4a1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Meets of subset f52175062246: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Meets of subset f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Meets of subset f52175062246 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Meets of subset f52175062246 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L41-L43

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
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
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {n : ℕ}
omit [Fintype K] [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_of_subset_f52175062246 {I I' : ∀ k, Finset (ι k)} (h : ∀ k, I k ⊆ I' k) (hI' : CellMeets y I') :
    CellMeets y I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«cellMeets_of_subset» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_of_subset_f52175062246
