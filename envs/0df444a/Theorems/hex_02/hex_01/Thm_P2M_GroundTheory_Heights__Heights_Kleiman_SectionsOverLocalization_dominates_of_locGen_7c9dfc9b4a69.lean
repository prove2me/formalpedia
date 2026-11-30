-- Prove2me | Theorems.hex_02.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_dominates_of_locGen_7c9dfc9b4a69
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_dominates_of_locGen_7c9dfc9b4a69
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:49.376449+00:00
-- url     : https://prove2.me/theorems/02019dd3-3823-52d4-9032-d0cee3ee5ed1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization dominates of loc Gen 7c9dfc9b4a69: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization dominates of loc Gen 7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization dominates of loc Gen 7c9dfc9b4a69 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization dominates of loc Gen 7c9dfc9b4a69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L347-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L347-L356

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
variable {N N' : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_dominates_of_locGen_7c9dfc9b4a69 {x : Fin (N + 1) → Ω} {x' : Fin (N' + 1) → Ω} (h : LocGen S x x') :
    IndefiniteRowSideFullHecke.Kleiman2.Dominates S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«dominates_of_locGen» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_dominates_of_locGen_7c9dfc9b4a69
