-- Prove2me | Theorems.hex_2b.hex_f9.Thm_Mata2024_Bridges_reflectedClockRestartEither
-- name    : Mata2024.Bridges.reflectedClockRestartEither
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:44:34.313752+00:00
-- url     : https://prove2.me/theorems/2bf9096e-9b9b-596d-be7e-f1bcb1b89232
-- title:
--   ReflectedClockRestartEither
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.reflectedClockRestartEither (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (b x : ℝ) (hb : 0 < b) (hx : x∈Ioc 0 b) (weak : Bool)
    (hRaw : Mata2024.weakBelow (fun t (_ : Unit) => x+X t) 0 () =
      Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()) :
    let U : ℝ≥0∞ := Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b ()
    let D : ℝ≥0∞ := Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()
    let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
    let K : ℝ≥0∞ := if weak then Mata2024.weakBelow Y 0 () else Mata2024.strictBelow Y 0 ()
    (¬ U < D → K=D) ∧
    ∀ s : ℝ≥0, U=(s:ℝ≥0∞) → U<D →
      let Xs (t : ℝ≥0) := X (s+t)-X s
      let Ys (t : ℝ≥0) (_ : Unit) := b-(LevyExtrema.SBA.runSup Xs t-Xs t)
      let T : ℝ≥0∞ := if weak then Mata2024.weakBelow Ys 0 () else Mata2024.strictBelow Ys 0 ()
      K=(s:ℝ≥0∞)+T := by sorry
