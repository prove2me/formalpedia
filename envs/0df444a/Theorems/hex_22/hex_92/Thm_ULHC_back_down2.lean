-- Prove2me | Theorems.hex_22.hex_92.Thm_ULHC_back_down2
-- name    : ULHC.back_down2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T03:25:23.658577+00:00
-- url     : https://prove2.me/theorems/22922aa8-0b31-4052-bcfe-eea061433851
-- title:
--   ULHC: back down2
-- statement:
--   The ULHC construction uses the back down2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Near.lean#L258-L269
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Near.lean#L258-L269

import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Definitions.hex_ff.hex_4b.Def_ULHC_Near
set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {F : Finset Edge} (hF : Deg2 V F) {c : Pt} {s : Side} {n : ℕ}
include hF
variable (hT : NoTypeIII V F)
include hT

theorem ULHC.back_down2 (hp : StripPat F c s n) (hn : 2 ≤ n) (hc : IsCell V c)
    (hsep : ¬ Conn F (back1 c s) (front1 c s)) : lat2 (nb c s.opp) s ∈ F := by sorry
