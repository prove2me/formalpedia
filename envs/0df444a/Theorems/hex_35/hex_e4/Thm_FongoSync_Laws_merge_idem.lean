-- Prove2me | Theorems.hex_35.hex_e4.Thm_FongoSync_Laws_merge_idem
-- name    : FongoSync.Laws.merge_idem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T08:05:48.056213+00:00
-- url     : https://prove2.me/theorems/35e462fd-b45e-42c9-8f9a-3a0f3516aa60
-- title:
--   Laws: merge idem
-- statement:
--   Merging a register with itself changes nothing.
--
--   Source: https://github.com/bongofongo/fongo-sync/blob/7e3f771e7c150a69dbbd87827b7ffe4525f219a7/FongoSync/Laws.lean#L60-L61
-- source:
--   https://github.com/bongofongo/fongo-sync/blob/7e3f771e7c150a69dbbd87827b7ffe4525f219a7/FongoSync/Laws.lean#L60-L61

import Definitions.hex_a9.hex_5b.Def_FongoSync_Examples
import Definitions.hex_ae.hex_71.Def_FongoSync_Model
import Definitions.hex_f2.hex_2c.Def_FongoSync_Run
import Definitions.hex_d4.hex_17.Def_FongoSync_Laws
import Theorems.hex_e6.hex_4e.Thm_FongoSync_merge_idem

set_option autoImplicit false
open FongoSync FongoSync.Laws
open FongoSync
variable {V : Type} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]

theorem FongoSync.Laws.merge_idem (s : Strategy) (a : Option (Entry V)) : merge s a a = a := by sorry
