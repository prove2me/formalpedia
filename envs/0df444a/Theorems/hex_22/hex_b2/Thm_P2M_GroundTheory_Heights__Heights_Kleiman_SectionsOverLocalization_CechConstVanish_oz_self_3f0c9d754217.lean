-- Prove2me | Theorems.hex_22.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_self_3f0c9d754217
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_self_3f0c9d754217
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:25:26.951741+00:00
-- url     : https://prove2.me/theorems/22b2d1e7-00f6-507d-85be-2b20c92fcd4e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish oz self 3f0c9d754217: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish oz self 3f0c9d754217 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish oz self 3f0c9d754217 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L241-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L241-L242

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
variable (z : Cell K ι 1 → V)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_self_3f0c9d754217 (a : ∀ k, ι k) (k : K) (u : ι k) : oz z a k u u = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechConstVanish».«oz_self» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_self_3f0c9d754217
