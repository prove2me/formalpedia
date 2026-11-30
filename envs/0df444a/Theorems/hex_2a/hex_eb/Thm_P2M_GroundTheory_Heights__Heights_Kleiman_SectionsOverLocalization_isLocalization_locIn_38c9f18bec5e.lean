-- Prove2me | Theorems.hex_2a.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_locIn_38c9f18bec5e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_locIn_38c9f18bec5e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:23.850326+00:00
-- url     : https://prove2.me/theorems/2aebf233-cb3c-5b54-b8a2-a99f83191560
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Localization loc In 38c9f18bec5e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Localization loc I
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Localization loc In 38c9f18bec5e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Localization loc In 38c9f18bec5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L30-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L30-L52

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_locIn_38c9f18bec5e (A : Subalgebra S Ω) (p : Ideal A) [p.IsPrime] :
    letI := (toLocIn A p).toAlgebra
    IsLocalization.AtPrime (IndefiniteRowSideFullHecke.Kleiman2.locIn A p) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isLocalization_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_locIn_38c9f18bec5e
