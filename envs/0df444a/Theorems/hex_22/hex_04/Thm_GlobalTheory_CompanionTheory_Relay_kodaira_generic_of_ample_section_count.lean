-- Prove2me | Theorems.hex_22.hex_04.Thm_GlobalTheory_CompanionTheory_Relay_kodaira_generic_of_ample_section_count
-- name    : GlobalTheory.CompanionTheory.Relay.kodaira_generic_of_ample_section_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:45:58.402405+00:00
-- url     : https://prove2.me/theorems/2204bbf1-8fb7-555f-ab49-93de397af191
-- title:
--   Relay: kodaira generic of ample section count
-- statement:
--   The Relay construction uses the kodaira generic of ample section count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/KodairaGenericOfAmpleSectionCount.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/KodairaGenericOfAmpleSectionCount.lean#L9-L10

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_87.hex_af.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuKodaira
import Definitions.hex_0d.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KodairaGenericOfAmpleSectionCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.Relay.kodaira_generic_of_ample_section_count : VeryAmpleNefPlusAmple.Statement → SectionCount.Statement → GroundTheory.Heights₂.Heights.HilbertSamuel.KodairaGeneric.Statement := by sorry
