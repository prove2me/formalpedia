-- Prove2me | Theorems.hex_22.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_eta_34f82f9271e8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_eta_34f82f9271e8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:49.459132+00:00
-- url     : https://prove2.me/theorems/22438d79-4e1e-5f17-9244-eb136b4605df
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Chart eta 34f82f9271e8: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Chart eta 34f82f9271e8
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Chart eta 34f82f9271e8 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Chart eta 34f82f9271e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L156-L158

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
import Definitions.hex_4d.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_EqZeroOrIsHomogeneousOfMemPolyPiece
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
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
variable {Ω : Type} {N m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_eta_34f82f9271e8 (c : ∀ k, graphIdx N m k) : c = graphChart (c (Sum.inl ())) (c (Sum.inr ())) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«graphChart_eta» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_eta_34f82f9271e8
