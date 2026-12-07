-- Prove2me | Theorems.hex_1c.hex_ef.Thm_Kyprianou_Ch10_Exercise102Repair_exercise102_transience_from_source
-- name    : Kyprianou.Ch10.Exercise102Repair.exercise102_transience_from_source
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:24:06.255802+00:00
-- url     : https://prove2.me/theorems/1cefeece-2ffc-5b9e-8897-20aace8bc89f
-- title:
--   Exercise 10.2(iii): convergence to infinity under critical conditioning
-- statement:
--   Use the proved occupation-density formula and the exact finite-history change of measure to obtain probability-one escape.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem Kyprianou.Ch10.Exercise102Repair.exercise102_transience_from_source
    {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (hg : Kyprianou.Ch10.StageD.MechanismGrows T)
    (hCritical : CriticalMechanism (Mechanism.psi T)) (x : Time) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) (W : Time → ℝ)
    (hW : Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W)

    (hc : Continuous W) (hWp : ∀ a : Time, 0 < a → 0 < W a) :
    C.tilted univ = 1 ∧
      (∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => X.path t w) atTop atTop) ∧
      C.tilted {w | Tendsto (fun t : Time => X.path t w) atTop atTop} = 1 := by sorry
