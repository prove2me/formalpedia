-- Prove2me | Theorems.hex_26.hex_7f.Thm_Mata2024_Bridges_rightContinuousDenseMonotoneExtension
-- name    : Mata2024.Bridges.rightContinuousDenseMonotoneExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:34:37.863881+00:00
-- url     : https://prove2.me/theorems/267f1a72-8ff3-5319-a1c0-93af6787dbed
-- title:
--   Right Continuous Dense Monotone Extension
-- statement:
--   Right Continuous Dense Monotone Extension. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rightContinuousDenseMonotoneExtension (D : Set ℝ≥0) (g : ℝ≥0→ℝ)
    (hD : ∀ a b : ℝ≥0, a < b → ∃ d ∈ D, a < d ∧ d < b)
    (hG : MonotoneOn g D) (h0 : ∀ t ∈ D, 0 ≤ g t) :
    let V (t : ℝ≥0) := sInf (g '' (D ∩ Ioi t))
    Monotone V ∧ 0 ≤ V 0 ∧ (∀ t, ContinuousWithinAt V (Ici t) t) ∧
      ∀ (t : ℝ≥0) (u : ℕ→ℝ≥0),
        (∀ n, u n ∈ D ∧ t < u n) → Tendsto u atTop (𝓝 t) →
          Tendsto (g ∘ u) atTop (𝓝 (V t)) := by sorry
