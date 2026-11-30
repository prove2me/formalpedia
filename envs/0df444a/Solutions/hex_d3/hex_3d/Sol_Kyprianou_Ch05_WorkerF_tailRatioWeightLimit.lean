-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.tailRatioWeightLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:19:37.756663+00:00
-- url     : https://prove2.me/submissions/9b17f43d-a4e1-464e-874d-e6d743543955

import Mathlib
import Theorems.hex_dc.hex_79.Thm_Kyprianou_Ch05_WorkerF_finiteTailAntitone
import Theorems.hex_11.hex_3e.Thm_Kyprianou_Ch05_WorkerF_weightedTailRatioDCT
import Theorems.hex_21.hex_d4.Thm_Kyprianou_Ch05_WorkerF_weightedExpIntegral
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


/-- Use the finite tail antitonicity and class-L hypothesis in the weighted dominated convergence theorem. -/
theorem solution
    (μ : Measure ℝ) (alpha beta : ℝ)
    (hL : IsTailRatioClassL μ alpha) (hb : 0 < beta) :
    Tendsto (fun x : ℝ => ∫ y in Ioi (0 : ℝ), beta * Real.exp (-beta*y) *
      ((μ (Ioi (x+y))).toReal / (μ (Ioi x)).toReal))
      atTop (nhds (beta/(alpha+beta))) := by
  letI : IsFiniteMeasure μ := ⟨hL.2.2.1⟩
  let H : ℝ → ℝ := fun x => (μ (Ioi x)).toReal
  let w : ℝ → ℝ := fun y => beta * Real.exp (-beta*y)
  have hA : Antitone H := Kyprianou.Ch05.WorkerF.finiteTailAntitone μ
  have hw : Continuous w := by fun_prop
  have hwi : IntegrableOn w (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul beta
  have h := Kyprianou.Ch05.WorkerF.weightedTailRatioDCT
    H w alpha hA.measurable hA
    (fun _ => ENNReal.toReal_nonneg) hL.2.2.2.2.1
    hw.measurable (fun _ _ => mul_nonneg hb.le (Real.exp_pos _).le)
    hwi hL.2.2.2.2.2
  rw [Kyprianou.Ch05.WorkerF.weightedExpIntegral alpha beta hL.1 hb] at h
  exact h

