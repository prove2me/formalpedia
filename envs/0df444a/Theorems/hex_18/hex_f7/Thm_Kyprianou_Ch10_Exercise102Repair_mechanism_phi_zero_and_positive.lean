-- Prove2me | Theorems.hex_18.hex_f7.Thm_Kyprianou_Ch10_Exercise102Repair_mechanism_phi_zero_and_positive
-- name    : Kyprianou.Ch10.Exercise102Repair.mechanism_phi_zero_and_positive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:39:46.316262+00:00
-- url     : https://prove2.me/theorems/18f7cba4-cb43-56d7-ab18-467e5aaa3f60
-- title:
--   The growing non-supercritical mechanism has zero largest root
-- statement:
--   The negative-slope criterion rules out a positive root; above zero the growing mechanism is positive.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem Kyprianou.Ch10.Exercise102Repair.mechanism_phi_zero_and_positive
    (T : Mechanism.Parameters) (hk : T.killing = 0) (hg : MechanismGrows T)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (ψ : ℝ → ℝ) (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T (Real.toNNReal θ))
    (hroot : PhiIsLargestRoot ψ 0) :
    Phi ψ 0 = 0 ∧ ∀ θ : ℝ, 0 < θ → 0 < ψ θ := by sorry
