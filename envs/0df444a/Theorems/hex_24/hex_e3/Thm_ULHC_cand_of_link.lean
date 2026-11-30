-- Prove2me | Theorems.hex_24.hex_e3.Thm_ULHC_cand_of_link
-- name    : ULHC.cand_of_link
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T03:58:46.215797+00:00
-- url     : https://prove2.me/theorems/24e3ecb1-7f74-4a3d-a67c-2547da066b05
-- title:
--   ULHC: cand of link
-- statement:
--   The ULHC construction uses the cand of link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/LinkGraph.lean#L179-L184
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/LinkGraph.lean#L179-L184

import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
import Definitions.hex_f7.hex_95.Def_ULHC_LinkGraph
set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {G : Finset Edge}

theorem ULHC.cand_of_link {b c : StripSpec} (h1 : 1 ≤ b.n)
    (hb : ∀ j < b.n, IsCell V (cellJ b.c b.s j)) (hl : CR2 V G b c) : c ∈ cand V G := by sorry
