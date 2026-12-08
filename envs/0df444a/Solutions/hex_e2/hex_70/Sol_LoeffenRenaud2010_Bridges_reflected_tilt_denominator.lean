-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.reflected_tilt_denominator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:17:56.404828+00:00
-- url     : https://prove2.me/submissions/45fe768a-c383-481d-9a48-39ea92fbe0f1

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Ring

open MeasureTheory Set Kyprianou.Ch08
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (θ b d : ℝ) (hD : HasDerivAt W d b) :
    derivWithin (tiltedScale θ W) (Ici b) b +
      θ * tiltedScale θ W b = Real.exp (-θ*b) * d := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-θ*y)) (Real.exp (-θ*b)*(-θ)) b := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id b).const_mul (-θ)).exp
  have h := (he.fun_mul hD).hasDerivWithinAt (s:=Ici b)
  rw [show tiltedScale θ W = (fun y => Real.exp (-θ*y)*W y) from rfl,
    h.derivWithin (uniqueDiffWithinAt_Ici b)]
  ring
