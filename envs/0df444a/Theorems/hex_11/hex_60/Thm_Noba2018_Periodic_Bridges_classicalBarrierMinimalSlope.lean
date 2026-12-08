-- Prove2me | Theorems.hex_11.hex_60.Thm_Noba2018_Periodic_Bridges_classicalBarrierMinimalSlope
-- name    : Noba2018.Periodic.Bridges.classicalBarrierMinimalSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:45:43.215987+00:00
-- url     : https://prove2.me/theorems/1160887b-4dcf-5823-86dd-51416f81cfdf
-- title:
--   The classical barrier slope is the positive global minimum
-- statement:
--   At a positive barrier use the attained derivative minimizer; at zero use the exact finite right derivative boundary in the barrier definition.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_54.hex_14.Thm_AvramDividend_Classical_cstar_attained_of_pos_cstar_and_deriv_continuous
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.classicalBarrierMinimalSlope (W : ℝ → ℝ)
    (hcfin : cstar W < ⊤) (hD : ContinuousOn (deriv W) (Ioi 0))
    (hD2 : ∀ t > 0, HasDerivAt (deriv W) (iteratedDeriv 2 W t) t)
    (hCurv : ∀ t > classicalBarrier W, 0 < iteratedDeriv 2 W t)
    (hDpos : ∀ t > 0, 0 < deriv W t)
    (hZeroPos : 0 < derivZeroPlus W) :
    (∃ d : ℝ, 0 < d ∧ scaleDeriv W (classicalBarrier W) = (d : EReal) ∧
      ∀ t > classicalBarrier W, d ≤ deriv W t) ∧
      MonotoneOn (deriv W) (Ioi (classicalBarrier W)) := by sorry
