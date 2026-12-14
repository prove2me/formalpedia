-- Prove2me | Theorems.hex_25.hex_6d.Thm_FourCubes_Minimum_minimum_line_component_square_zero
-- name    : FourCubes.Minimum.minimum_line_component_square_zero
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:40:53.451044+00:00
-- url     : https://prove2.me/theorems/256d02ba-81e5-5026-9796-d8c2b20e0908
-- title:
--   Joining-line grade vanishes on the origin ideal square
-- statement:
--   Let ω satisfy its Eisenstein relation with injective coefficient evaluation, and let the inclusion into F be injective. For any distinct i,j, the component of the defined joining degree of every element of the square of the intersection's origin ideal is zero.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L904-L959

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
import Theorems.hex_65.hex_24.Thm_FourCubes_Minimum_component_zero_on_ideal_square
import Theorems.hex_f2.hex_ff.Thm_FourCubes_Minimum_minimum_line_homogeneous_factor_zero
import Theorems.hex_59.hex_98.Thm_FourCubes_Minimum_minimum_line_product_degree_split
import Theorems.hex_58.hex_dd.Thm_FourCubes_Minimum_minimum_origin_decomposes
import Theorems.hex_20.hex_f7.Thm_FourCubes_Minimum_minimum_zero_component_at_origin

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



















/-- The full ideal square has no component at the degree of any joining
line between distinct base points. -/
theorem minimum_line_component_square_zero (hω : ω^2 + ω + 1 = 0)
    (hbasis : Function.Injective (eisensteinValue ω)) (hinj : Function.Injective includePoly)
    {i j : Fin 6} (hij : i ≠ j) {p : R₀} (hp : p ∈ (minimumOriginIdeal ω includePoly) ^ 2) :
    minimumIntersectionComponent ω includePoly hinj (minimumJoiningDegree i j) p = 0 := by sorry


















end Intersection
end FourCubes.Minimum
