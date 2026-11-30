-- Prove2me | Theorems.hex_34.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_tri_f6a6ac5a6de7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_tri_f6a6ac5a6de7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:19.116322+00:00
-- url     : https://prove2.me/theorems/34a6d2fc-9d92-5e2c-98f4-f74e03363c4c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish oz tri f6a6ac5a6de7: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish o
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish oz tri f6a6ac5a6de7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish oz tri f6a6ac5a6de7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L261-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L261-L295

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
variable {G : ∀ k, Finset (ι k)} (hz : ∀ I : Cell K ι 2, (∀ k, I.1 k ⊆ G k) → constD K ι V 1 z I = 0)
include hz

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_tri_f6a6ac5a6de7 {a : ∀ k, ι k} (ha : ∀ l, a l ∈ G l) {k : K} {x u v : ι k} (hx : x ∈ G k) (hu : u ∈ G k)
    (hv : v ∈ G k) : oz z a k x v - oz z a k x u = oz z a k u v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechConstVanish».«oz_tri» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_tri_f6a6ac5a6de7
