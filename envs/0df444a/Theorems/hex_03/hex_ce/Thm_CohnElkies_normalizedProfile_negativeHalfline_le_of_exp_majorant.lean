-- Prove2me | Theorems.hex_03.hex_ce.Thm_CohnElkies_normalizedProfile_negativeHalfline_le_of_exp_majorant
-- name    : CohnElkies.normalizedProfile_negativeHalfline_le_of_exp_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.959427+00:00
-- url     : https://prove2.me/theorems/03ce6353-1872-49e1-9b7b-c1859122c2ee
-- title:
--   CohnElkies.normalizedProfile_negativeHalfline_le_of_exp_majorant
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
open scoped FourierTransform Interval RealInnerProductSpace Topology

theorem CohnElkies.normalizedProfile_negativeHalfline_le_of_exp_majorant
    {φ : ℝ → ℝ} (hφ : Integrable φ)
    {a B : ℝ} (ha : 0 < a)
    (hbound : ∀ v : ℝ, v ≤ 0 → |φ v| ≤ B * Real.exp (a * v)) :
    (∫ v in Iic (0 : ℝ), |φ v|) ≤ B / a := by sorry
