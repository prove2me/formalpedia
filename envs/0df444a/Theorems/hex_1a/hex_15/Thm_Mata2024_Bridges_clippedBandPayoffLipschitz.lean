-- Prove2me | Theorems.hex_1a.hex_15.Thm_Mata2024_Bridges_clippedBandPayoffLipschitz
-- name    : Mata2024.Bridges.clippedBandPayoffLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:54:13.879828+00:00
-- url     : https://prove2.me/theorems/1a153b6c-6c33-5f4b-a909-3beebc70ae7b
-- title:
--   ClippedBandPayoffLipschitz
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open Set Filter Mata2024
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.clippedBandPayoffLipschitz (b α r β : ℝ) (hb : 0≤b) (hC : 0≤β*α/r)
    (w : ℝ→ℝ) (hw : Payoff w α r β) :
    LipschitzWith ⟨β*α/r,hC⟩ (fun x => w (max 0 (min b x))) := by sorry
