-- Prove2me | Theorems.hex_04.hex_e4.Thm_Kyprianou_Ch10_Exercise102Repair_original_lower_exit_scale_ratio
-- name    : Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:05:33.940997+00:00
-- url     : https://prove2.me/theorems/04e43fd4-c784-5303-a7ee-bb40c8bd49cf
-- title:
--   The original lower-first exit uses the scale function at the distance to the upper barrier
-- statement:
--   Reflect the path about the upper barrier. The starting state of the spectrally negative reflection is z minus x. Apply Chapter 8 at zero discount.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction firstAbove firstBelow)

theorem Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (x : Time) (y z : ℝ) (hyx : y < (x : ℝ)) (hxz : (x : ℝ) < z)
    (W : Time → ℝ) (hW : IsZeroScaleFunction T W) (hc : Continuous W)
    (hE : MeasurableSet {w | firstBelow X y w < firstAbove X z w}) :
    X.law (x : ℝ) {w | firstBelow X y w < firstAbove X z w} =
      ENNReal.ofReal (W (Real.toNNReal (z-(x : ℝ))) / W (Real.toNNReal (z-y))) := by sorry
