-- Prove2me | Theorems.hex_26.hex_d5.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_truncated_agrees_before_horizon
-- name    : Kyprianou.Ch08.StageB.strict_ruin_clock_truncated_agrees_before_horizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:15:24.865542+00:00
-- url     : https://prove2.me/theorems/26d5cb6b-b26c-5f70-8ae4-cc6d6d88e65f
-- title:
--   Truncated strict ruin clocks depend only on the pre-horizon path
-- statement:
--   Two paths agreeing strictly before a horizon have equal strict lower-passage clocks after capping at that horizon, even if they differ at the horizon.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Kyprianou.Ch08
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.strict_ruin_clock_truncated_agrees_before_horizon {Ω : Type} (X Y : ℝ≥0 → Ω → ℝ) (w : Ω)
    (H : WithTop ℝ≥0) (c : ℝ)
    (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < H → X t w = Y t w) :
    min (tauMinus X c w) H = min (tauMinus Y c w) H := by sorry
