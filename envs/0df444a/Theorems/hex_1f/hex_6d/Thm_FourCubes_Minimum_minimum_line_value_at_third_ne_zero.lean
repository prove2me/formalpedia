-- Prove2me | Theorems.hex_1f.hex_6d.Thm_FourCubes_Minimum_minimum_line_value_at_third_ne_zero
-- name    : FourCubes.Minimum.minimum_line_value_at_third_ne_zero
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:17:11.840689+00:00
-- url     : https://prove2.me/theorems/1f6d54bb-5743-55f5-8bb4-c7827d036716
-- title:
--   Nonvanishing of a joining line at a third base point
-- statement:
--   Let K be a field with ω²+ω+1=0 for which the defined Eisenstein evaluation is injective. For distinct i,j,k among the six base points, the linear form given by the joining-line coefficients of i,j has nonzero value at k.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumIntersection.lean#L351-L368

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



























































theorem minimum_line_value_at_third_ne_zero {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ l : Fin 3, minimumLineCoefficients ω i j l * basePointCoordinate ω k l) ≠ 0 := by sorry



end FourCubes.Minimum
