-- Prove2me | Theorems.hex_30.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_iff_dominates_c852671d699a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_iff_dominates_c852671d699a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:21.368463+00:00
-- url     : https://prove2.me/theorems/3054829c-b3a0-5c94-bdb0-8bd79b0fa206
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Domination iff dominates c852671d699a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Domination if
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Domination iff dominates c852671d699a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Domination iff dominates c852671d699a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L358-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L358-L362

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_iff_dominates_c852671d699a (x : Fin (N + 1) → Ω) (x' : Fin (N' + 1) → Ω) :
    Kleiman.IsDomination S x x' ↔
      IndefiniteRowSideFullHecke.Kleiman2.Dominates S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isDomination_iff_dominates» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_iff_dominates_c852671d699a
