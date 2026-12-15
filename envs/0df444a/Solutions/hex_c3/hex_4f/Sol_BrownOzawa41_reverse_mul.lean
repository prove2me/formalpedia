-- Prove2me | solution 1 for BrownOzawa41.reverse_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:12.455114+00:00
-- url     : https://prove2.me/submissions/8d73df63-2c1b-4e86-8df6-73071404dc88

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
theorem solution (hs : ∀ (g : G) (a : A), star (g • a) = g • star a)
    (x y : SkewMonoidAlgebra A G) : adj (x * y) = adj y * adj x := by
  induction x using SkewMonoidAlgebra.induction_on' with
  | add x z hx hz => rw [add_mul, adj_add, hx, hz, adj_add, mul_add]
  | single g a =>
    induction y using SkewMonoidAlgebra.induction_on' with
    | add y z hy hz => rw [mul_add, adj_add, hy, hz, adj_add, add_mul]
    | single k b => simp [star_mul, hs, mul_smul, smul_mul']
