-- Prove2me | Theorems.hex_15.hex_64.Thm_LateralTheory_KummerTheory_LHCut_CokAff_of
-- name    : LateralTheory.KummerTheory.LHCut.CokAff_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:17.672336+00:00
-- url     : https://prove2.me/theorems/15640295-a64b-5cce-bc7c-8d185cbabbbf
-- title:
--   LHCut: Cok Aff of
-- statement:
--   The LHCut construction uses the Cok Aff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CokAffPf.lean#L19-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CokAffPf.lean#L19-L83

import Definitions.hex_72.hex_8d.Def_Development_EtaleCohomology_KummerTheory_LocCokPf
import Definitions.hex_6b.hex_96.Def_Development_EtaleCohomology_KummerTheory_CokAffPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.CokAff_of (hS : StrictHenselization) (hC : Cont) (hL : LhNat) : CokAff := by sorry
