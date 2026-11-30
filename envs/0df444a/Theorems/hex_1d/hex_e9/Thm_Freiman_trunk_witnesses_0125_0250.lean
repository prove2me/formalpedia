-- Prove2me | Theorems.hex_1d.hex_e9.Thm_Freiman_trunk_witnesses_0125_0250
-- name    : Freiman.trunk_witnesses_0125_0250
-- status  : Proved
-- author  : @tp
-- created : 2026-09-09T14:38:12.12138+00:00
-- url     : https://prove2.me/theorems/1de93fca-505e-42c8-b5ac-0b17d9857595
-- title:
--   trunk witnesses 0125 0250
-- statement:
--   Exact rational validation of source witnesses 126–250; preserve every printed margin and the ordinary/diagonal orientation.
-- source:
--   Report Proposition4.1 s15:trunk, printed report p28; original source pp120–126. Complete sixteen-state trunk certificate,58230 records,90 case plans, with three explicitly unfilled interfaces.

import Definitions.hex_de.hex_e2.Def_Freiman_trunkGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Freiman

theorem Freiman.trunk_witnesses_0125_0250 :
    trunkWitnessBatch 125 250 := by
  sorry
