-- Prove2me | solution 2 for HurwitzQ.mem_hurwitzIntegersQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:06.378814+00:00
-- url     : https://prove2.me/submissions/02fa3f0c-d4ec-42cf-bc70-ef3ff71b2266

import Definitions.hex_80.hex_a1.Def_HurwitzQ_hurwitzIntegersQ
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Ring

open Quaternion QuaternionAlgebra HurwitzQ
theorem solution (q : ℍ[ℚ]) :
    q ∈ hurwitzIntegersQ ↔ allIntCoordsQ q ∨ allHalfIntCoordsQ q := by 
  exact Iff.rfl
