-- Prove2me | Theorems.hex_27.hex_b9.Thm_Kyprianou_Ch08_StageB_gou_H_transform_continuous_below_barrier
-- name    : Kyprianou.Ch08.StageB.gou_H_transform_continuous_below_barrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:37:44.660239+00:00
-- url     : https://prove2.me/theorems/27b94a28-9dfd-5144-8999-eff51adb48fa
-- title:
--   OU H-transform is continuous and monotone below an integrable barrier
-- statement:
--   If the H weight is integrable at the upper barrier a, it is integrable at every lower state. The H transform is nondecreasing and continuous on the half-line up to and including a.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology Kyprianou.Ch08
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.gou_H_transform_continuous_below_barrier (ψ : ℝ → ℝ) (r ν a : ℝ) (ha : HIsIntegrable ψ r ν a) :
    (∀ x ≤ a, HIsIntegrable ψ r ν x) ∧
    MonotoneOn (Htransform ψ r ν) (Iic a) ∧
    ContinuousOn (Htransform ψ r ν) (Iic a) := by sorry
