-- Prove2me | Theorems.hex_45.hex_1c.Thm_CohnElkies_complexFrullaniShiftParameter_integrable
-- name    : CohnElkies.complexFrullaniShiftParameter_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:54.348956+00:00
-- url     : https://prove2.me/theorems/451c7791-87ff-417e-89b0-dff15fe765e4
-- title:
--   CohnElkies.complexFrullaniShiftParameter_integrable
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology

theorem CohnElkies.complexFrullaniShiftParameter_integrable
    {z : ℂ} (hz : 0 < z.re) :
    Integrable
      (Function.uncurry (fun s x : ℝ =>
        complexFrullaniKernel (z + (s : ℂ)) 1 x))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
        (volume.restrict (Ioi 0))) := by sorry
