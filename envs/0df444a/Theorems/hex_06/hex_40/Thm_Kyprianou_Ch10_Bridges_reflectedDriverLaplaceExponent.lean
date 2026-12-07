-- Prove2me | Theorems.hex_06.hex_40.Thm_Kyprianou_Ch10_Bridges_reflectedDriverLaplaceExponent
-- name    : Kyprianou.Ch10.Bridges.reflectedDriverLaplaceExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T08:58:12.158643+00:00
-- url     : https://prove2.me/theorems/0640caaa-aa66-550f-a860-400e8da3393b
-- title:
--   Reflected driver preserves the source Laplace exponent
-- statement:
--   Under the same initial-state law, the downward Laplace transform of the original increments is the upward transform of the reflected coordinates.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- For a non-killed original driver under its own initial-state measure,
the reflected zero-origin coordinate has precisely the Chapter 8 exponent. -/

theorem Kyprianou.Ch10.Bridges.reflectedDriverLaplaceExponent {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hT : Kyprianou.Ch10.HasKilledLaplaceExponent X (fun _ => (⊤ : ℝ≥0∞)) T)
    (x : ℝ) (D : Kyprianou.Ch08.ProcessData Ω)
    (hP : D.law = X.law x) (hX : D.X = fun t w => x - X.path t w) :
    Kyprianou.Ch08.IsLaplaceExponent D
      (fun β => Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal β)) := by sorry
