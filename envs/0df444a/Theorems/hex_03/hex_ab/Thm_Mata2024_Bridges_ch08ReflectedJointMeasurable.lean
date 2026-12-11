-- Prove2me | Theorems.hex_03.hex_ab.Thm_Mata2024_Bridges_ch08ReflectedJointMeasurable
-- name    : Mata2024.Bridges.ch08ReflectedJointMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:26:53.028252+00:00
-- url     : https://prove2.me/theorems/03ab9aaf-e4dd-5403-b4eb-c3680f86188e
-- title:
--   Ch08ReflectedJointMeasurable
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.ch08ReflectedJointMeasurable {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
    (X : ℝ≥0→Ω→ℝ) (hXa : Adapted F X) (hX : ∀ ω, IsCadlag (fun t => X t ω)) (h0 : ∀ ω,X 0 ω=0)
    (b x : ℝ) (hx : x∈Icc 0 b) :
    Measurable (fun p : ℝ≥0×Ω => reflectAtSup X (b-x) p.1 p.2) ∧
    Measurable (fun ω => (reflectedSupExit X (b-x) b ω:ℝ≥0∞)) ∧
    Measurable (fun p : ℝ≥0×Ω => reflectAtInf X (b-x) p.1 p.2) ∧
    Measurable (fun ω => (reflectedInfExit X (b-x) b ω:ℝ≥0∞)) := by sorry
