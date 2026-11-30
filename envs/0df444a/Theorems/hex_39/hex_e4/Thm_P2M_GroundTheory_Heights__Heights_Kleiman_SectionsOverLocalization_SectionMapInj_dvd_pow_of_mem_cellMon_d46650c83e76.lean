-- Prove2me | Theorems.hex_39.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_dvd_pow_of_mem_cellMon_d46650c83e76
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_dvd_pow_of_mem_cellMon_d46650c83e76
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:34:42.755966+00:00
-- url     : https://prove2.me/theorems/39e407a2-c308-5160-87ff-595f525a2096
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section Map Inj dvd pow of mem cell Mon d46650c83e76: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Sect
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section Map Inj dvd pow of mem cell Mon d46650c83e76 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section Map Inj dvd pow of mem cell Mon d46650c83e76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowSmulEqZero.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowSmulEqZero.lean#L20-L31

import Mathlib
import Definitions.hex_5b.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideFurther
import Definitions.hex_98.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowSmulEqZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon IsMGraded)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SectionMapInj
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_dvd_pow_of_mem_cellMon_d46650c83e76 (c : ∀ k, ι k) {t : MRingOver S ι} (ht : t ∈ cellMon S (chartCell c).1) :
    ∃ n : ℕ, t ∣ chartMon S c ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SectionMapInj».«dvd_pow_of_mem_cellMon» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_dvd_pow_of_mem_cellMon_d46650c83e76
