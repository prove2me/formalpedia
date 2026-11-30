-- Prove2me | Theorems.hex_00.hex_0e.Thm_ULHC_deg_back2
-- name    : ULHC.deg_back2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T03:53:00.457586+00:00
-- url     : https://prove2.me/theorems/000ec4e9-4ac9-4758-ad96-ec0f84ea246e
-- title:
--   ULHC: deg back2
-- statement:
--   The ULHC construction uses the deg back2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Near.lean#L51-L57
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Near.lean#L51-L57

import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Definitions.hex_ff.hex_4b.Def_ULHC_Near
set_option autoImplicit true
open ULHC
open Finset
variable (c : Pt) (s : Side)

theorem ULHC.deg_back2 (F : Finset Edge) :
    deg F (back2 c s) =
      ind F (lat2 c s) + ind F (back c s) + ind F (lat2 (nb c s.opp) s) +
        ind F (back (nb c (latB s)) s) := by sorry
