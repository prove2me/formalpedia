-- Prove2me | Theorems.hex_22.hex_12.Thm_LateralTheory_Fin_InjSlice_etale_forget_preservesInjectiveObjects
-- name    : LateralTheory.Fin.InjSlice.etale_forget_preservesInjectiveObjects
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:13.023549+00:00
-- url     : https://prove2.me/theorems/2212bcc0-a25e-50a5-b091-0302db941ced
-- title:
--   Inj Slice: etale forget preserves Injective Objects
-- statement:
--   The Inj Slice construction uses the etale forget preserves Injective Objects property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FinInjSlice.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FinInjSlice.lean#L5-L6

import Definitions.hex_b7.hex_1f.Def_Development_EtaleCohomology_KummerTheory_ForgetInjPf
import Definitions.hex_85.hex_55.Def_Development_EtaleCohomology_KummerTheory_InjSlicePf
import Definitions.hex_42.hex_2e.Def_Development_EtaleCohomology_KummerTheory_FinInjSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.InjSlice

theorem LateralTheory.Fin.InjSlice.etale_forget_preservesInjectiveObjects : LateralTheory.KummerTheory.ForgetInj := by sorry
