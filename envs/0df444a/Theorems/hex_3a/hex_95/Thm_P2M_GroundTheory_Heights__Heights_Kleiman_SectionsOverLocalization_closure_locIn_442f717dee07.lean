-- Prove2me | Theorems.hex_3a.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closure_locIn_442f717dee07
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closure_locIn_442f717dee07
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:31.55117+00:00
-- url     : https://prove2.me/theorems/3a95eb7d-c219-533e-bf2b-ca9fd9292bc2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization closure loc In 442f717dee07: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization closure loc In 442f717dee07
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization closure loc In 442f717dee07 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization closure loc In 442f717dee07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L18-L25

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closure_locIn_442f717dee07 (A : Subalgebra S Ω) (p : Ideal A) [p.IsPrime] :
    Subfield.closure (IndefiniteRowSideFullHecke.Kleiman2.locIn A p : Set Ω) = Subfield.closure (A : Set Ω) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«closure_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closure_locIn_442f717dee07
