-- Prove2me | Theorems.hex_24.hex_5f.Thm_ULHC_front1_nb_opp
-- name    : ULHC.front1_nb_opp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T04:00:16.583585+00:00
-- url     : https://prove2.me/theorems/245f9f40-2313-4214-b152-b7bb842e6c34
-- title:
--   ULHC: front1 nb opp
-- statement:
--   The ULHC construction uses the front1 nb opp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Complete.lean#L50-L51
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Complete.lean#L50-L51

import Definitions.hex_0d.hex_ee.Def_ULHC_Reverse
import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
set_option autoImplicit true
open ULHC
open Finset

theorem ULHC.front1_nb_opp (c : Pt) (s : Side) : front1 (nb c s.opp) s = back1 c s := by sorry
