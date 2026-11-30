-- Prove2me | Theorems.hex_0e.hex_b6.Thm_GapCVP_Comparator_encodeInstance_eq_original
-- name    : GapCVP.Comparator.encodeInstance_eq_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:16.962274+00:00
-- url     : https://prove2.me/theorems/0eb60556-5e89-47c4-bb5c-4d7a4a60cd73
-- title:
--   GapCVP.Comparator.encodeInstance_eq_original
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | GapCVP | external Lean 4.33.1 validation; bundle SHA256 48b1efd821d2a3e34fadc0f98ff0604b418a7647736e5b368a2e5f6364a2fcb0

import Mathlib
import Definitions.hex_d0.hex_ab.Def_GapCVP
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open StateTransition (EvalsToInTime)
open GapCVP
open GapCVP.TraceGolf (oneStep rebound)
noncomputable section
open scoped BigOperators
open GapCVP.Comparator

theorem GapCVP.Comparator.encodeInstance_eq_original (I : Instance) :
    encodeInstance I =
      GapCVP.BinaryEncoding.encodeGapCVPInstance
        (toOriginal I) := by sorry
