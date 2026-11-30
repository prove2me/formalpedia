-- Prove2me | Theorems.hex_44.hex_21.Thm_BianchiIX_rootPrimitive_on_unit
-- name    : BianchiIX.rootPrimitive_on_unit
-- status  : Proved
-- author  : @trppppp
-- created : 2026-11-04T20:28:48.198448+00:00
-- url     : https://prove2.me/theorems/44211988-2e28-4a7e-a3a3-4308e322b60e
-- title:
--   The root primitive on the unit interval
-- statement:
--   Define
--   $$\chi(t)=\max(1-t,0),\qquad P(t)=\int_0^t\chi(u)\,du,\qquad
--   \mathcal R_{s,d,e}(x)=s+edsP(ex/s).$$
--   The integral is oriented, and division uses the total reciprocal $0^{-1}=0$.
--   For $0\leq t\leq1$, $P(t)=t-t^2/2$.
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Analysis/RootExtension.lean#L36-L48

import Definitions.hex_83.hex_51.Def_BianchiIX_Analysis_RootExtension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory
open scoped Topology
open BianchiIX
noncomputable section

theorem BianchiIX.rootPrimitive_on_unit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rootPrimitive t = t - t ^ 2 / 2 := by sorry
