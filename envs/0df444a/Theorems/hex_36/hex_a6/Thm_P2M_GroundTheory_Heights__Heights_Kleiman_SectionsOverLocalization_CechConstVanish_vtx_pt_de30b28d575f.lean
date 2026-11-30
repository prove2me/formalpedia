-- Prove2me | Theorems.hex_36.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_vtx_pt_de30b28d575f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_vtx_pt_de30b28d575f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:32:42.72448+00:00
-- url     : https://prove2.me/theorems/36a6b8d3-0c4a-44e5-9789-5c6656d0dbda
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish vtx pt de30b28d575f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish v
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish vtx pt de30b28d575f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish vtx pt de30b28d575f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L509-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L509-L510

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_vtx_pt_de30b28d575f (a : ∀ k, ι k) : vtx (pt a) = a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechConstVanish».«vtx_pt» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_vtx_pt_de30b28d575f
