-- Prove2me | Theorems.hex_01.hex_71.Thm_FourCubes_Minimum_missing_slot_forces_vanishing
-- name    : FourCubes.Minimum.missing_slot_forces_vanishing
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:17:38.52157+00:00
-- url     : https://prove2.me/theorems/01718be1-357c-50fe-b926-a457118b3f21
-- title:
--   A missing multidegree slot forces a coefficient to vanish
-- statement:
--   Over a field K, let z and b be coefficient vectors indexed by three and six coordinates, respectively. If weight_i=0 and e_i divides the product of the monomial with exponent vector weight and the defined cleared linear numerator of z,b, then b_i=0.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumIntersection.lean#L21-L59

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





/-- A missing e-slot forces the corresponding linear coefficient to vanish.
Evaluate the cleared numerator at eᵢ=0, all other e's equal to one,
yᵢ=1, and all Z's equal to zero. -/
theorem missing_slot_forces_vanishing {K : Type*} [Field K]
    (zCoeff : Fin 3 → K) (bCoeff : Fin 6 → K)
    (weight : Fin 6 → ℕ) (i : Fin 6) (hi : weight i = 0)
    (hregular : (X (.inl i) : MvPolynomial TestVariable K) ∣
      (∏ j : Fin 6, X (.inl j) ^ weight j) * linearNumerator zCoeff bCoeff) :
    bCoeff i = 0 := by sorry

























































end FourCubes.Minimum
