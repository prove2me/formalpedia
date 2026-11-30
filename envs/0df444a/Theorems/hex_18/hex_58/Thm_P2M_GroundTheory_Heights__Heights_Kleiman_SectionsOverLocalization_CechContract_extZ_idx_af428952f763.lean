-- Prove2me | Theorems.hex_18.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_extZ_idx_af428952f763
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_extZ_idx_af428952f763
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:02:09.224413+00:00
-- url     : https://prove2.me/theorems/18586b79-1ffd-4092-b478-6e9724c2196b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract ext Z idx af428952f763: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract ext Z
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract ext Z idx af428952f763 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract ext Z idx af428952f763 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L86-L88

import Mathlib
import Definitions.hex_0d.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerBis
import Definitions.hex_cd.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SgnSingleton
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
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechContract
variable (S : Type) [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_extZ_idx_af428952f763 {p : ℕ} (s : Kleiman.Cech.Cochain (fun _ : Kleiman.Chart x => Ω) p)
    (I : Kleiman.Cech.Idx (Kleiman.support x) p) : extZ s I.1.1 = s I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechContract».«extZ_idx» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_extZ_idx_af428952f763
