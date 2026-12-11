-- Prove2me | Theorems.hex_0c.hex_10.Thm_Mata2024_Bridges_rawUpperMarkKernelPathwise
-- name    : Mata2024.Bridges.rawUpperMarkKernelPathwise
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:33:07.74521+00:00
-- url     : https://prove2.me/theorems/0c10d508-420d-5cfb-8ed5-825ae4a71c03
-- title:
--   RawUpperMarkKernelPathwise
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawUpperMarkKernelPathwise (Y X : ℝ≥0→ℝ) (hY : IsCadlag Y) (hX : IsCadlag X)
    (s : ℝ≥0) (hs : 0 < s) (hCont : ContinuousWithinAt Y (Iio s) s)
    (hBefore : ∀ t < s,X t=Y t) (b x z q : ℝ) (hAt : X s=Y s+z)
    (f H : ℝ→ℝ) :
    let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) (_ : Unit) :=
      b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
    let T := strictBelow (U x X) 0 ()
    let D := strictBelow (U x Y) 0 ()
    let I (K : ℝ≥0→Unit→ℝ) (T : WithTop ℝ≥0) :=
      ∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0) < T then Real.exp (-q*t)*f (K t.toNNReal ()) else 0
    I (U x X) (min T s)+(if (s:WithTop ℝ≥0) ≤ T then disc q s else 0)*H (U x X s ()) =
    I (U x Y) (min D s)+(if (s:WithTop ℝ≥0) ≤ D then disc q s else 0)*H (min b (U x Y s ()+z)) := by sorry
