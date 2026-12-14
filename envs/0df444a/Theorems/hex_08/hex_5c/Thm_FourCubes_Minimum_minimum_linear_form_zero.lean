-- Prove2me | Theorems.hex_08.hex_5c.Thm_FourCubes_Minimum_minimum_linear_form_zero
-- name    : FourCubes.Minimum.minimum_linear_form_zero
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:17:32.761843+00:00
-- url     : https://prove2.me/theorems/085c9020-ecea-565b-8fd3-cfeb72a2a9f0
-- title:
--   Three distinct base points detect a zero linear form
-- statement:
--   Under the same field and injective Eisenstein evaluation assumptions, a vector of three linear-form coefficients whose evaluations vanish at three pairwise distinct base points must be zero.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumIntersection.lean#L158-L184

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial





























/-- The computed Eisenstein determinant remains nonzero in a coefficient
field equipped with the independent basis 1, ω. -/
theorem minimum_linear_form_zero {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (zCoeff : Fin 3 → K) (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : minimumBaseLinearValue ω zCoeff i = 0) (hj : minimumBaseLinearValue ω zCoeff j = 0)
    (hk : minimumBaseLinearValue ω zCoeff k = 0) : zCoeff = 0 := by sorry

































end FourCubes.Minimum
