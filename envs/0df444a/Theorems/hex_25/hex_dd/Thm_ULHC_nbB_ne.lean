-- Prove2me | Theorems.hex_25.hex_dd.Thm_ULHC_nbB_ne
-- name    : ULHC.nbB_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T04:00:52.513084+00:00
-- url     : https://prove2.me/theorems/25dd22b3-86dc-427c-8d35-cb94e7aee0cd
-- title:
--   ULHC: nb B ne
-- statement:
--   The ULHC construction uses the nb B ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Complete.lean#L67-L68
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Complete.lean#L67-L68

import Definitions.hex_0d.hex_ee.Def_ULHC_Reverse
import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
set_option autoImplicit true
open ULHC
open Finset

theorem ULHC.nbB_ne (d : Pt) (s : Side) : nb d (latB s) ≠ d := by sorry
