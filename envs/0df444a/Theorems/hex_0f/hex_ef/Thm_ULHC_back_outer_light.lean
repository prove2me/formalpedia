-- Prove2me | Theorems.hex_0f.hex_ef.Thm_ULHC_back_outer_light
-- name    : ULHC.back_outer_light
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T03:20:20.013583+00:00
-- url     : https://prove2.me/theorems/0fefc061-f575-4a4e-849b-dbf0008f33e0
-- title:
--   ULHC: back outer light
-- statement:
--   The ULHC construction uses the back outer light property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Near.lean#L121-L144
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Near.lean#L121-L144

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

theorem ULHC.back_outer_light (hp : StripPat F c s n) (hn : 2 ≤ n) (hc : IsCell V c)
    (hsep : ¬ Conn F (back1 c s) (front1 c s)) : back (nb c (latA s)) s ∉ F := by sorry
