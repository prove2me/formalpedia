-- Prove2me | solution 1 for LefebvreVariations.kaplansky_idempotent_abelian
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:05:32.604145+00:00
-- url     : https://prove2.me/submissions/9d4cd27f-2de6-46d8-9d2c-3b77a934062e

import Mathlib

/-- A torsion-free commutative group has two unique products: it embeds in its divisible hull,
a `ℚ`-vector space, which has `TwoUniqueSums`. -/
theorem twoUniqueProds_of_commGroup_isMulTorsionFree (G : Type) [CommGroup G]
    [IsMulTorsionFree G] : TwoUniqueProds G :=
  TwoUniqueProds.of_injective_mulHom
    (MonoidHom.toMulHom (AddMonoidHom.toMultiplicative
      (DivisibleHull.coeAddMonoidHom (Additive G))))
    (DivisibleHull.coe_injective (M := Additive G)) inferInstance

theorem solution (K : Type) [Field K] (G : Type) [CommGroup G]
    (hG : ∀ g : G, IsOfFinOrder g → g = 1) (a : MonoidAlgebra K G) (ha : IsIdempotentElem a) :
    a = 0 ∨ a = 1 := by
  have : IsMulTorsionFree G := .of_not_isOfFinOrder fun a ha h => ha (hG a h)
  have := twoUniqueProds_of_commGroup_isMulTorsionFree G
  exact IsIdempotentElem.iff_eq_zero_or_one.mp ha
