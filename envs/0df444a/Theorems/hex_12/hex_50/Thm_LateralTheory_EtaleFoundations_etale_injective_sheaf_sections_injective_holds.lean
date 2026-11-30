-- Prove2me | Theorems.hex_12.hex_50.Thm_LateralTheory_EtaleFoundations_etale_injective_sheaf_sections_injective_holds
-- name    : LateralTheory.EtaleFoundations.etale_injective_sheaf_sections_injective_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:41:31.247719+00:00
-- url     : https://prove2.me/theorems/12503965-50e4-5837-9fcc-42d9c15172c2
-- title:
--   Etale Foundations: etale injective sheaf sections injective holds
-- statement:
--   The Etale Foundations construction uses the etale injective sheaf sections injective holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleInjectiveSheafSectionsInjectiveHolds.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleInjectiveSheafSectionsInjectiveHolds.lean#L29-L34

import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_60.hex_3c.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveSheafSectionsInjectiveHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.EtaleFoundations.TwResSecInj

theorem LateralTheory.EtaleFoundations.etale_injective_sheaf_sections_injective_holds : LateralTheory.EtaleFoundations.EtaleInjectiveSheafSectionsInjective := by sorry
