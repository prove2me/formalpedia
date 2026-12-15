-- Prove2me | solution 1 for BrownOzawa41.FourierModel.bimodular
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:44.283611+00:00
-- url     : https://prove2.me/submissions/0bbb7619-b4af-408d-a80f-84b2c20d9b09

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41
import Theorems.hex_5f.hex_61.Thm_BrownOzawa41_bimodule

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
variable {B : Type*} [CStarAlgebra B]
open BrownOzawa41.FourierModel
variable (M : FourierModel G A B)
theorem solution (x : B) (a b : A) :
    M.E (M.j (single 1 a) * x * M.j (single 1 b)) = a * M.E x * b := by
  refine M.dense.induction_on x ?_ ?_
  · exact isClosed_eq (M.E.continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const))
      ((continuous_const.mul M.E.continuous).mul continuous_const)
  · intro y
    rw [← map_mul, ← map_mul, eval, eval, bimodule]
