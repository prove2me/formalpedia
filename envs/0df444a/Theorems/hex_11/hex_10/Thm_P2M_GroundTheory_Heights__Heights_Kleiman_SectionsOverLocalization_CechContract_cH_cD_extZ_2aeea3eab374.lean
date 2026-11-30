-- Prove2me | Theorems.hex_11.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_cH_cD_extZ_2aeea3eab374
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_cH_cD_extZ_2aeea3eab374
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:31:02.404136+00:00
-- url     : https://prove2.me/theorems/1110d621-c1c8-587a-bdd0-71f08ee2c619
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract c H c D ext Z 2aeea3eab374: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract c H c D ext Z 2aeea3eab374 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract c H c D ext Z 2aeea3eab374 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L104-L114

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_cH_cD_extZ_2aeea3eab374 {j₀ : Fin (N + 1)} (hj₀ : j₀ ∈ Kleiman.support x) {p : ℕ}
    (s : Kleiman.Cech.Cochain (fun _ : Kleiman.Chart x => Ω) p)
    (hds : Kleiman.Cech.d (fun _ : Kleiman.Chart x => Ω) (omegaRes S x) p s = 0)
    (I : Kleiman.Cech.Idx (Kleiman.support x) p) : cH j₀ (cD (extZ s)) I.1.1 = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechContract».«cH_cD_extZ» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_cH_cD_extZ_2aeea3eab374
