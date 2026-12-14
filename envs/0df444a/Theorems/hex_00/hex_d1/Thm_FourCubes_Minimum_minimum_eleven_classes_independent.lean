-- Prove2me | Theorems.hex_00.hex_d1.Thm_FourCubes_Minimum_minimum_eleven_classes_independent
-- name    : FourCubes.Minimum.minimum_eleven_classes_independent
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:04:01.346755+00:00
-- url     : https://prove2.me/theorems/00d12428-b94b-510d-8a24-122ede1df83f
-- title:
--   minimum eleven classes independent
-- statement:
--   For an Eisenstein root with injective coefficient evaluation and an injective inclusion of the test polynomial ring into a field, the eleven cotangent table classes are linearly independent over the coefficient field modulo the square of the origin ideal of the intersection algebra.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L1016-L1042

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Theorems.hex_f9.hex_ca.Thm_FourCubes_Minimum_independent_classes_of_component_separation
import Theorems.hex_16.hex_df.Thm_FourCubes_Minimum_minimum_exceptional_component_square_zero
import Theorems.hex_25.hex_6d.Thm_FourCubes_Minimum_minimum_line_component_square_zero
import Theorems.hex_1f.hex_6d.Thm_FourCubes_Minimum_minimum_line_value_at_third_ne_zero

set_option autoImplicit false

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial

































































section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly































/-- Independence of the eleven specified classes modulo the square of the
origin ideal in the actual intersection ring. -/
theorem minimum_eleven_classes_independent (hω : ω^2 + ω + 1 = 0)
    (hbasis : Function.Injective (eisensteinValue ω)) (hinj : Function.Injective includePoly) :
    LinearIndependent K (fun l =>
      ((minimumOriginIdeal ω includePoly) ^ 2).mkQ (minimumCotangentTable ω includePoly hinj l)) := by sorry






end Intersection
end FourCubes.Minimum
