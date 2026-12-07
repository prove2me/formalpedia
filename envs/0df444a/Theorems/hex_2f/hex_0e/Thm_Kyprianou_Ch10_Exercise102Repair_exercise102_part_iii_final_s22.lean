-- Prove2me | Theorems.hex_2f.hex_0e.Thm_Kyprianou_Ch10_Exercise102Repair_exercise102_part_iii_final_s22
-- name    : Kyprianou.Ch10.Exercise102Repair.exercise102_part_iii_final_s22
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:47:26.238874+00:00
-- url     : https://prove2.me/theorems/2f0ebcc2-760b-57fa-b508-5cbf1b8492df
-- title:
--   Exercise 10.2(iii): corrected exit identity and transience
-- statement:
--   Combine probability-one escape with the upper exit law, using the numerator from the book solution equation S.22.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction IsLevyConditioning firstAbove firstBelow)

theorem Kyprianou.Ch10.Exercise102Repair.exercise102_part_iii_final_s22 {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (hg : MechanismGrows T) (hCritical : CriticalMechanism (Mechanism.psi T))
    (x : Time) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) (W : Time → ℝ)
    (hW : IsZeroScaleFunction T W) (hc : Continuous W) (hWp : ∀ a : Time, 0 < a → 0 < W a) :
    (∀ y z : ℝ, 0 ≤ y → y < (x : ℝ) → (x : ℝ) < z →
      C.tilted {w | firstAbove X z w < firstBelow X y w} =
        ENNReal.ofReal (1 - (y/(x : ℝ)) *
          (W (Real.toNNReal (z-(x : ℝ))) / W (Real.toNNReal (z-y))))) ∧
    C.tilted {w | Tendsto (fun t : Time => X.path t w) atTop atTop} = 1 := by sorry
