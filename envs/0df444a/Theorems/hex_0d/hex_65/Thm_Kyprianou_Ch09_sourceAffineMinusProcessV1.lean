-- Prove2me | Theorems.hex_0d.hex_65.Thm_Kyprianou_Ch09_sourceAffineMinusProcessV1
-- name    : Kyprianou.Ch09.sourceAffineMinusProcessV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:47:25.475631+00:00
-- url     : https://prove2.me/theorems/0d654d70-ce6c-5971-9fbc-755f1ba6a402
-- title:
--   The drift-removed reflection of a real Lévy process is Lévy
-- statement:
--   For a real Lévy process X and a deterministic slope d, the process t ↦ d t − X_t is again Lévy on the original probability space.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

/-- The exact affine transformation used to recover the drift-removed subordinator. -/

theorem Kyprianou.Ch09.sourceAffineMinusProcessV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : LevyFoundations.IsLevyProcess X P) (d : ℝ) :
    LevyFoundations.IsLevyProcess (fun t w => d * (t : ℝ) - X t w) P := by sorry
