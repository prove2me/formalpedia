-- Prove2me | Theorems.hex_45.hex_de.Thm_LateralTheory_E_LocSHPf_henselian_of_aic
-- name    : LateralTheory.E.LocSHPf.henselian_of_aic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:54.419258+00:00
-- url     : https://prove2.me/theorems/45de39ba-a9dc-548c-a36c-cfc8d48308c6
-- title:
--   Loc SHPf: henselian of aic
-- statement:
--   The Loc SHPf construction uses the henselian of aic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSHPf.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSHPf.lean#L66-L67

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

theorem LateralTheory.E.LocSHPf.henselian_of_aic (R : Type) [CommRing R] [IsLocalRing R] (hR : AIC R) : HenselianLocalRing R := by sorry
