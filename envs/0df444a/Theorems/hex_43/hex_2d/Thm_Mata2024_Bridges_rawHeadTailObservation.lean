-- Prove2me | Theorems.hex_43.hex_2d.Thm_Mata2024_Bridges_rawHeadTailObservation
-- name    : Mata2024.Bridges.rawHeadTailObservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:00.688951+00:00
-- url     : https://prove2.me/theorems/432d9a74-2e29-571d-bc78-b528722bee1b
-- title:
--   Raw Head Tail Observation
-- statement:
--   Raw Head Tail Observation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawHeadTailObservation {E U : Type} [MeasurableSpace E] [MeasurableSpace U] (i : E)
    (V : ℝ≥0×U → ℝ×E) (hV : Measurable V) :
    let A := ℝ≥0×(ℝ≥0→ℝ)×ℝ
    ∃ W : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable W ∧
      (∀ X : ℝ≥0→ℝ, (∀ t, ContinuousWithinAt X (Ici t) t) → ∀ t, W (t,X) = X t) ∧
      ∃ G : ℝ≥0×(A×U) → ℝ×E, Measurable G ∧
      ∀ (T : ℝ≥0) (X : ℝ≥0→ℝ) (m : ℝ) (u : U) (t : ℝ≥0),
        G (t,(T,X,m),u) = if t < T then (W (t,X),i) else
          (W (T,X)+m+(V (t-T,u)).1,(V (t-T,u)).2) := by sorry
