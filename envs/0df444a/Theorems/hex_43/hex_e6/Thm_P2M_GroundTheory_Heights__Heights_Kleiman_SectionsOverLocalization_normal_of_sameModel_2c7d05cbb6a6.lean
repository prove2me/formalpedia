-- Prove2me | Theorems.hex_43.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_normal_of_sameModel_2c7d05cbb6a6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_normal_of_sameModel_2c7d05cbb6a6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:31.67214+00:00
-- url     : https://prove2.me/theorems/43e6a3bd-f836-565b-889a-4a3dba167ff8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization normal of same Model 2c7d05cbb6a6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization normal of same Model 2c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization normal of same Model 2c7d05cbb6a6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization normal of same Model 2c7d05cbb6a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L77-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L77-L92

import Mathlib
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_f9.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPointOfSameModel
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_normal_of_sameModel_2c7d05cbb6a6 {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι' k) → Ω} (h : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y y')
    (hn : IndefiniteRowSideFullHecke.Kleiman2.IsNormalModel S y') : IndefiniteRowSideFullHecke.Kleiman2.IsNormalModel S y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«normal_of_sameModel» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_normal_of_sameModel_2c7d05cbb6a6
