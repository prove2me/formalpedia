-- Prove2me | solution 1 for Freiman.trunk_specs_sound
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:40:30.343627+00:00
-- url     : https://prove2.me/submissions/bbe54003-ed02-46ea-8731-4f6820763908

import Definitions.hex_de.hex_e2.Def_Freiman_trunkGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Theorems.hex_69.hex_64.Thm_Freiman_trunk_specs_from_state
import Theorems.hex_43.hex_99.Thm_Freiman_trunk_endpoint_transfer
import Theorems.hex_c3.hex_ed.Thm_Freiman_trunk_endpoint_semantics
import Theorems.hex_e8.hex_19.Thm_Freiman_trunk_greater_semantics
import Theorems.hex_72.hex_3f.Thm_Freiman_trunk_catalog_sound

open Freiman

theorem solution (p : LowerPair) (k : Fin 16) (pi par : ℕ) (hm : TrunkMode p k pi par) :
    ∀ sp ∈ trunkSpecs (trunkPlanAt (trunkCatalog.states k) pi), trunkSpecHolds p sp := by
  exact trunk_specs_from_state trunk_endpoint_semantics trunk_greater_semantics
    (trunk_endpoint_transfer trunk_endpoint_semantics trunk_greater_semantics)
    p k pi par hm (trunk_catalog_sound k)
