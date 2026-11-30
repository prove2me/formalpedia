-- Prove2me | Theorems.hex_29.hex_18.Thm_LateralTheory_E_LocSHPf_aic_localization
-- name    : LateralTheory.E.LocSHPf.aic_localization
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:53.447628+00:00
-- url     : https://prove2.me/theorems/2918962a-8aae-55ab-bc8a-931a2b6e1de8
-- title:
--   Loc SHPf: aic localization
-- statement:
--   The Loc SHPf construction uses the aic localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSHPf.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSHPf.lean#L8-L40

import Definitions.hex_9e.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ZarLocalPf
import Definitions.hex_5c.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LocSHPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocSHPf

theorem LateralTheory.E.LocSHPf.aic_localization (S : Type) [CommRing S] (hS : AIC S) (M : Submonoid S) (R : Type) [CommRing R]
    [Algebra S R] [IsLocalization M R] : AIC R := by sorry
