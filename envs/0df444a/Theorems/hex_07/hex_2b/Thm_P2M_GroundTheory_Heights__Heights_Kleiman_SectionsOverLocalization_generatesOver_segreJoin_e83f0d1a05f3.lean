-- Prove2me | Theorems.hex_07.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_segreJoin_e83f0d1a05f3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_segreJoin_e83f0d1a05f3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:29.215912+00:00
-- url     : https://prove2.me/theorems/072b0621-9970-5143-a9f9-310fd4459374
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over segre Join e83f0d1a05f3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over seg
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over segre Join e83f0d1a05f3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over segre Join e83f0d1a05f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L170-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L170-L180

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_segreJoin_e83f0d1a05f3 (β : K → ℤ) (n : ℕ) (η : Fin n → Ω) :
    GeneratesOver S (segreJoin y) (pullDeg β) η ↔ GeneratesOver S y β η := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«generatesOver_segreJoin» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_segreJoin_e83f0d1a05f3
