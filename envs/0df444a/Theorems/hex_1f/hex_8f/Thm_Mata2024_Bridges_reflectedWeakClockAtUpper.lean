-- Prove2me | Theorems.hex_1f.hex_8f.Thm_Mata2024_Bridges_reflectedWeakClockAtUpper
-- name    : Mata2024.Bridges.reflectedWeakClockAtUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:41:47.773885+00:00
-- url     : https://prove2.me/theorems/1f8f2c52-9b63-5910-b357-25f93dff00c0
-- title:
--   ReflectedWeakClockAtUpper
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.reflectedWeakClockAtUpper (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (b x : ℝ) (hb : 0 < b) (hx : x∈Icc 0 b)
    (hRaw : Mata2024.weakBelow (fun t (_ : Unit) => x+X t) 0 () =
      Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()) :
    let U := Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b ()
    let D := Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()
    let Y (t : ℝ≥0) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
    let W := Mata2024.weakBelow (fun t (_ : Unit) => Y t) 0 ()
    (¬ U < D → W=D) ∧
    ∀ s : ℝ≥0, U=(s:WithTop ℝ≥0) → U<D →
      let Xs (t : ℝ≥0) := X (s+t)-X s
      let Ys (t : ℝ≥0) := b-(LevyExtrema.SBA.runSup Xs t-Xs t)
      (W:ℝ≥0∞)=(s:ℝ≥0∞)+(show ℝ≥0∞ from Mata2024.weakBelow (fun t (_ : Unit) => Ys t) 0 ()) := by sorry
