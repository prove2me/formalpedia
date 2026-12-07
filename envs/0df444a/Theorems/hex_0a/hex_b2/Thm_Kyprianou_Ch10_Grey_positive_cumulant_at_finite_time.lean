-- Prove2me | Theorems.hex_0a.hex_b2.Thm_Kyprianou_Ch10_Grey_positive_cumulant_at_finite_time
-- name    : Kyprianou.Ch10.Grey.positive_cumulant_at_finite_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:54:07.720001+00:00
-- url     : https://prove2.me/theorems/0ab2636a-e769-5efe-8522-682cff21be3c
-- title:
--   A positive initial cumulant stays positive at finite times
-- statement:
--   A convex chord bounds the nonnegative mechanism above by a linear function below the initial parameter. Exponential comparison prevents the actual cumulant from reaching zero at any finite time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Slope

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.positive_cumulant_at_finite_time (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (h0 : Mechanism.psi T 0 = 0)
    (hn : ∀ r : Time, 0 ≤ Mechanism.psi T r)
    (t : ℝ) (ht : 0 ≤ t) (θ : Time) (hθ : 0 < θ) :
    0 < u t θ := by sorry
