-- Prove2me | solution 1 for BrownOzawa41.recover
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:12.586875+00:00
-- url     : https://prove2.me/submissions/91a349d7-d94d-4aed-8c8f-709a31d969e5

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
theorem solution (x : SkewMonoidAlgebra A G) (g : G) :
    expect (x * single g⁻¹ 1) = x.coeff g := by simp [expect]
