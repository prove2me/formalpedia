-- Prove2me | Theorems.hex_14.hex_a8.Thm_ULHC_interCount_even
-- name    : ULHC.interCount_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:50:30.438023+00:00
-- url     : https://prove2.me/theorems/14a870ed-c137-493b-b227-b96cbbab917b
-- title:
--   ULHC: inter Count even
-- statement:
--   The ULHC construction uses the inter Count even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Chain.lean#L80-L147
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Chain.lean#L80-L147

import Definitions.hex_5e.hex_0f.Def_ULHC_V2
import Definitions.hex_da.hex_e4.Def_ULHC_Chain
set_option autoImplicit true
open ULHC
open Finset Classical
variable {V : Finset Pt} {F : Finset Edge} (hF : Deg2 V F) (hT : NoTypeIII V F)
include hF hT

theorem ULHC.interCount_even {w : Pt} (hw : IsCell V w) : interCount V F w % 2 = 0 := by sorry
