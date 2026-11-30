-- Prove2me | Theorems.hex_37.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_locMax_of_not_mem_4a5952ea7053
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_locMax_of_not_mem_4a5952ea7053
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:33:59.778129+00:00
-- url     : https://prove2.me/theorems/370bfa2a-0e52-5e6d-a2cb-a6441ede9cfb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem loc Max of not mem 4a5952ea7053: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem loc Max o
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem loc Max of not mem 4a5952ea7053 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem loc Max of not mem 4a5952ea7053 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L133-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L133-L138

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_locMax_of_not_mem_4a5952ea7053 {A : Subalgebra S Ω} {p : Ideal A} [hp : p.IsPrime] {a : A} (ha : a ∉ p) :
    (⟨a, le_locInV A p a.2⟩ : locAlg A p) ∉ locMax A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«not_mem_locMax_of_not_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_locMax_of_not_mem_4a5952ea7053
