-- Prove2me | solution 1 for BrownOzawa41.FourierModel.faithful_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:44.440588+00:00
-- url     : https://prove2.me/submissions/03068b55-19d5-465e-aaa4-d6856f6c8ac3

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41
import Theorems.hex_e8.hex_6c.Thm_BrownOzawa41_parseval

section
noncomputable section
namespace BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]

section Order
variable [PartialOrder A] [StarOrderedRing A]

theorem coefficient_bound (x : SkewMonoidAlgebra A G) (g : G) :
    x.coeff g * star (x.coeff g) ≤ expect (x * adj x) := by
  rw [parseval]
  by_cases hg : g ∈ x.support
  · exact Finset.single_le_sum (f := fun i => x.coeff i * star (x.coeff i))
      (fun i _ => mul_star_self_nonneg _) hg
  · have hz : x.coeff g = 0 := by simpa [mem_support_iff] using hg
    rw [hz, zero_mul]
    exact Finset.sum_nonneg fun _ _ => mul_star_self_nonneg _

end Order
section Completion
variable {B : Type*} [CStarAlgebra B]

namespace FourierModel
variable (M : FourierModel G A B)

variable [PartialOrder A] [StarOrderedRing A]

theorem bound (x : B) (g : G) : M.c g x * star (M.c g x) ≤ M.E (x * star x) := by
  refine M.dense.induction_on x ?_ ?_
  · exact isClosed_le ((M.c g).continuous.mul (M.c g).continuous.star)
      (M.E.continuous.comp (continuous_id.mul continuous_id.star))
  · intro y
    rw [M.coeff, ← M.adjoint, ← map_mul, eval]
    exact coefficient_bound y g

variable [PartialOrder B] [StarOrderedRing B]

end FourierModel
end Completion
end BrownOzawa41
end

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
variable {B : Type*} [CStarAlgebra B]
open BrownOzawa41.FourierModel
variable (M : FourierModel G A B)
variable [PartialOrder A] [StarOrderedRing A]
theorem solution :
    (∀ x : B, M.E (star x * x) = 0 → x = 0) ↔
    (∀ x : B, (∀ g, M.c g x = 0) → x = 0) := by
  constructor
  · intro hf x hx
    have hz (y : B) : M.E (x * star y) = 0 := by
      refine M.dense.induction_on y ?_ ?_
      · exact isClosed_eq (M.E.continuous.comp
          (continuous_const.mul continuous_id.star)) continuous_const
      · intro z
        induction z using SkewMonoidAlgebra.induction_on' with
        | add a b ha hb => rw [map_add, star_add, mul_add, map_add, ha, hb, add_zero]
        | single g a =>
          have pairing (w : B) : M.E (w * star (M.j (single g a))) = M.c g w * star a := by
            refine M.dense.induction_on w ?_ ?_
            · exact isClosed_eq (M.E.continuous.comp (continuous_id.mul continuous_const))
                ((M.c g).continuous.mul continuous_const)
            · intro t
              rw [← M.adjoint, ← map_mul, eval, adj_single, M.coeff]
              simp [expect]
          rw [pairing, hx, zero_mul]
    have := hf (star x) (by simpa using hz x)
    simpa using this
  · intro hs x hx
    suffices star x = 0 by simpa using this
    apply hs
    intro g
    have he := le_antisymm ((M.bound (star x) g).trans (by simpa using hx.le))
      (mul_star_self_nonneg _)
    have hz := (CStarRing.star_mul_self_eq_zero_iff (star (M.c g (star x)))).mp
      (by simpa using he)
    simpa using hz
