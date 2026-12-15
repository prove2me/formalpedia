-- Prove2me | solution 1 for BrownOzawa41.parseval
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:12.386059+00:00
-- url     : https://prove2.me/submissions/e50738b0-ea01-4fae-95d1-05bccfa1013f

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
theorem solution (x y : SkewMonoidAlgebra A G) :
    expect (x * adj y) = ∑ g ∈ x.support, x.coeff g * star (y.coeff g) := by
  simp [expect, coeff_mul_left, sum_def']
