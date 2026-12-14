-- Prove2me | Theorems.hex_23.hex_17.Thm_IntegerBoxSieve_exists_shear_constant_leadingCoeff
-- name    : IntegerBoxSieve.exists_shear_constant_leadingCoeff
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:19:20.068037+00:00
-- url     : https://prove2.me/theorems/23171d6e-ca05-5a3a-a4a1-6cdeff22d156
-- title:
--   A shear with nonzero constant leading coefficient
-- statement:
--   For any nonzero integral polynomial f in n+1 variables, there is an integral shear direction c in n coordinates such that the leading coefficient of the sheared polynomial in the distinguished variable is a nonzero integer constant.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/PolynomialShear.lean#L158-L222

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Theorems.hex_a9.hex_3d.Thm_IntegerBoxSieve_shearedPolynomial_top_coeff

set_option autoImplicit false

namespace IntegerBoxSieve

open MvPolynomial



















/-- An integral shear can make the leading coefficient in the new
distinguished variable a nonzero integer. -/
theorem exists_shear_constant_leadingCoeff {n : ℕ}
    (f : MvPolynomial (Fin (n+1)) ℤ) (hf : f ≠ 0) :
    ∃ c : Fin n → ℤ, ∃ a : ℤ, a ≠ 0 ∧ (shearedPolynomial c f).leadingCoeff = C a := by sorry

end IntegerBoxSieve
