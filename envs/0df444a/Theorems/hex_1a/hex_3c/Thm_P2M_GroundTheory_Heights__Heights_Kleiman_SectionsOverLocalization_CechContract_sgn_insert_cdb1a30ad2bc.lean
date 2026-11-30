-- Prove2me | Theorems.hex_1a.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_sgn_insert_cdb1a30ad2bc
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_sgn_insert_cdb1a30ad2bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:31:05.371132+00:00
-- url     : https://prove2.me/theorems/1a3c2ce7-6806-5401-8854-9583f51848c6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract sgn insert cdb1a30ad2bc: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract sgn i
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract sgn insert cdb1a30ad2bc construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract sgn insert cdb1a30ad2bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L13-L19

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
variable {n : ℕ} {M : Type*} [AddCommGroup M]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_sgn_insert_cdb1a30ad2bc {J : Finset (Fin n)} {a : Fin n} (ha : a ∉ J) (j : Fin n) :
    Kleiman.Cech.sgn (insert a J) j = if a < j then -Kleiman.Cech.sgn J j else Kleiman.Cech.sgn J j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechContract».«sgn_insert» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_sgn_insert_cdb1a30ad2bc
