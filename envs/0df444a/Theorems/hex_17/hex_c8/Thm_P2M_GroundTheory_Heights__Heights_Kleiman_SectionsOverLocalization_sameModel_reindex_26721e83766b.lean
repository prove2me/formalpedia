-- Prove2me | Theorems.hex_17.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_reindex_26721e83766b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_reindex_26721e83766b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:56.279989+00:00
-- url     : https://prove2.me/theorems/17c89bc8-9e7d-55f6-ba74-ffcbccca2e23
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model reindex 26721e83766b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model reindex 26721e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model reindex 26721e83766b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model reindex 26721e83766b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/DominationDegreeFormOfReading.lean#L49-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/DominationDegreeFormOfReading.lean#L49-L70

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_c4.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PDomination
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_00.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_b5.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreRest
import Definitions.hex_52.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreBis
import Definitions.hex_f0.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OnePt
import Definitions.hex_86.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DominationDegreeFormOfReading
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
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_reindex_26721e83766b (R : Type) [CommRing R] [Algebra R Ω] {κ : Type} {N : ℕ} (v : κ → Ω)
    (e : κ ≃ Fin (N + 1)) :
    IndefiniteRowSideFullHecke.Kleiman2.SameModel R (IndefiniteRowSideFullHecke.Kleiman2.oneBlock v) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (v ∘ e.symm)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«sameModel_reindex» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_reindex_26721e83766b
