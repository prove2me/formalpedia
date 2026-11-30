-- Prove2me | Theorems.hex_3c.hex_44.Thm_ULHC_T_midBT_ret
-- name    : ULHC.T.midBT_ret
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T03:12:50.000569+00:00
-- url     : https://prove2.me/theorems/3c4487e7-bb3d-4cfb-87fa-bcd1acbd8b08
-- title:
--   T: mid BT ret
-- statement:
--   The T construction uses the mid BT ret property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Timed/Strips.lean#L181-L182
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Timed/Strips.lean#L181-L182

import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_6c.hex_ce.Def_ULHC_CostStrips
import Definitions.hex_d8.hex_b3.Def_ULHC_Timed_Strips
set_option autoImplicit true
open ULHC ULHC.T
open Finset

theorem ULHC.T.midBT_ret (b : StripSpec) (z : Pt) : (midBT b z).ret = midB b z := by sorry
