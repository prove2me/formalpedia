-- Prove2me | Theorems.hex_21.hex_88.Thm_CohnElkies_lowerRiemannLog_halfInteger_tail_integral_le
-- name    : CohnElkies.lowerRiemannLog_halfInteger_tail_integral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:01.402116+00:00
-- url     : https://prove2.me/theorems/21886504-6d51-4b72-973b-2d451768aa55
-- title:
--   CohnElkies.lowerRiemannLog_halfInteger_tail_integral_le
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
open Filter MeasureTheory Metric Set
open scoped ENNReal Interval Topology

theorem CohnElkies.lowerRiemannLog_halfInteger_tail_integral_le
    (k : ℕ) {ℓ T : ℝ}
    (hℓeq : ℓ = (k : ℝ) + 1 / 2)
    (hT : T ≠ 0) :
    ℓ * (∫ x in ((k : ℝ) / ℓ)..1,
      lowerRiemannLog T x) ≤
        (1 / 2 : ℝ) * lowerRiemannLog T 1 := by sorry
