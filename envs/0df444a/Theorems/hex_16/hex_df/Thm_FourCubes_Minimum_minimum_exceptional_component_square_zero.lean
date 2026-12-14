-- Prove2me | Theorems.hex_16.hex_df.Thm_FourCubes_Minimum_minimum_exceptional_component_square_zero
-- name    : FourCubes.Minimum.minimum_exceptional_component_square_zero
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:36:19.891106+00:00
-- url     : https://prove2.me/theorems/16df1826-aa12-5f1c-80af-a5a4daf755d5
-- title:
--   Exceptional component vanishes on the origin ideal square
-- statement:
--   For the defined intersection algebra under an injective inclusion, every element of the square of its origin ideal has zero projected component in the weight of any exceptional variable e_i.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L843-L869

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











/-- None of the six exceptional degrees occurs in the square of the
actual origin ideal of the intersection. -/
theorem minimum_exceptional_component_square_zero (hinj : Function.Injective includePoly)
    (i : Fin 6) {p : R₀} (hp : p ∈ (minimumOriginIdeal ω includePoly) ^ 2) :
    minimumIntersectionComponent ω includePoly hinj (minimumVariableWeight (.inl i)) p = 0 := by sorry


























end Intersection
end FourCubes.Minimum
