-- Prove2me | Theorems.hex_44.hex_b6.Thm_LateralTheory_KummerTheory_IndPf_Ind_of
-- name    : LateralTheory.KummerTheory.IndPf.Ind_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:26:15.15617+00:00
-- url     : https://prove2.me/theorems/44b674b9-3b8b-4207-80d2-1ac9f2a7302c
-- title:
--   Ind Pf: Ind of
-- statement:
--   The Ind Pf construction uses the Ind of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ISupFinSuccEq.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ISupFinSuccEq.lean#L69-L83

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_55.hex_f3.Def_Development_EtaleCohomology_KummerTheory_ISupFinSuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.IndPf
open LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.IndPf.Ind_of : LateralTheory.KummerTheory.ContCut.Ind := by sorry
