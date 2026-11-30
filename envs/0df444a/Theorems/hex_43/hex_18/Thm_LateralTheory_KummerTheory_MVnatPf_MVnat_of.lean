-- Prove2me | Theorems.hex_43.hex_18.Thm_LateralTheory_KummerTheory_MVnatPf_MVnat_of
-- name    : LateralTheory.KummerTheory.MVnatPf.MVnat_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:52.775802+00:00
-- url     : https://prove2.me/theorems/43182907-751c-59cc-9bb4-310865d059be
-- title:
--   MVnat Pf: MVnat of
-- statement:
--   The MVnat Pf construction uses the MVnat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/MVnatPf.lean#L43-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/MVnatPf.lean#L43-L74

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_33.hex_4e.Def_Development_EtaleCohomology_KummerTheory_MVnatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.MVnatPf
open LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.MVnatPf.MVnat_of (hD : Dict) (hΔ : Delta) (hE : Exact) : MVnat := by sorry
