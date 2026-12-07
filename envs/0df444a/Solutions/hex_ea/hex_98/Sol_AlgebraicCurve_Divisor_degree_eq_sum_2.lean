-- Prove2me | solution 2 for AlgebraicCurve.Divisor.degree_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:16:31.083931+00:00
-- url     : https://prove2.me/submissions/ab1c5e33-3487-434a-a3cd-7db47018feb0

import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve
theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] (D : Divisor K F) :
    Divisor.degree D = ∑ v ∈ D.support, D v * (v.deg : ℤ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
