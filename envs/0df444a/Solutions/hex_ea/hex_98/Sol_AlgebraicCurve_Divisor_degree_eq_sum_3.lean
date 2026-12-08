-- Prove2me | solution 3 for AlgebraicCurve.Divisor.degree_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:30:19.800295+00:00
-- url     : https://prove2.me/submissions/4d51d0d4-3f12-4a71-9fce-80d158c4e2aa

import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve
theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] (D : Divisor K F) :
    Divisor.degree D = ∑ v ∈ D.support, D v * (v.deg : ℤ) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
