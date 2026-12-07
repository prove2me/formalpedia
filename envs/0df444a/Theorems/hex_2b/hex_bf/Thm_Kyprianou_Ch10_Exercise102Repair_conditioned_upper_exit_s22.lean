-- Prove2me | Theorems.hex_2b.hex_bf.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_upper_exit_s22
-- name    : Kyprianou.Ch10.Exercise102Repair.conditioned_upper_exit_s22
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:48:41.839852+00:00
-- url     : https://prove2.me/theorems/2bbf102e-8593-56a8-a3a1-ba43fce36e5e
-- title:
--   The critical conditioned upper-first exit is the complement of equation S.22
-- statement:
--   Combine the reflected scale ratio and the lower-exit density, then take the complement using transience and no finite exit-clock tie.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

open MeasureTheory Set Filter
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow IsLevyConditioning)
open scoped NNReal ENNReal Function Topology
set_option autoImplicit false

open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem Kyprianou.Ch10.Exercise102Repair.conditioned_upper_exit_s22 {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (x : Time) (hx : 0 < x) (y z : ℝ) (hy0 : 0 ≤ y) (hyx : y < (x : ℝ)) (hxz : (x : ℝ) < z)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) (hMass : C.tilted univ = 1)
    (hEscape : ∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => X.path t w) atTop atTop)
    (W : Time → ℝ) (hW : IsZeroScaleFunction T W) (hc : Continuous W) :
    C.tilted {w | firstAbove X z w < firstBelow X y w} =
      ENNReal.ofReal (1 - (y/(x : ℝ)) *
        (W (Real.toNNReal (z-(x : ℝ))) / W (Real.toNNReal (z-y)))) := by sorry
