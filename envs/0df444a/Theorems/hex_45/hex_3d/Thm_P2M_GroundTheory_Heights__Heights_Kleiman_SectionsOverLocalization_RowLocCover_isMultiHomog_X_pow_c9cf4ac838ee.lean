-- Prove2me | Theorems.hex_45.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_X_pow_c9cf4ac838ee
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_X_pow_c9cf4ac838ee
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:35:32.62875+00:00
-- url     : https://prove2.me/theorems/453d88ff-29d9-5639-99f0-c72a96efe5e6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover is Multi Homog X pow c9cf4ac838ee: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc C
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover is Multi Homog X pow c9cf4ac838ee construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover is Multi Homog X pow c9cf4ac838ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L29-L41

import Mathlib
import Definitions.hex_bb.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideBis
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_04.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalNeZeroOfMemCellMon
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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver chartRingOver cellMon)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_X_pow_c9cf4ac838ee [DecidableEq K] (k : K) (i : ι k) (n : ℕ) :
    IsMultiHomog (X ⟨k, i⟩ ^ n : MRingOver S ι) (Pi.single k n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowLocCover».«isMultiHomog_X_pow» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_X_pow_c9cf4ac838ee
