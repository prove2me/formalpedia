-- Prove2me | Theorems.hex_0c.hex_2f.Thm_IntegerBoxSieve_EliminationCertificate_dvd_eval_eliminant
-- name    : IntegerBoxSieve.EliminationCertificate.dvd_eval_eliminant
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:51:47.507358+00:00
-- url     : https://prove2.me/theorems/0c2f41a0-c8eb-5bd0-820b-7ae0d8d59993
-- title:
--   Divisibility of an eliminant at a common residue zero
-- statement:
--   For an elimination certificate C of an integral polynomial family H, choose a base assignment u, distinguished coordinate t and integer p. If p divides every H_i evaluated at the lifted point (t,u+c t), then p divides C's eliminant evaluated at u.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/CoprimeEliminationCertificate.lean#L80-L99

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate

set_option autoImplicit false

namespace IntegerBoxSieve

open MvPolynomial







/-- If a common integer divisor divides the values at a point, it
divides the eliminant at the projected point. -/
theorem EliminationCertificate.dvd_eval_eliminant {n : ℕ} {ι : Type*}
    {H : ι → MvPolynomial (Fin (n+1)) ℤ} {first : ι}
    (C₀ : EliminationCertificate H first) (u : Fin n → ℤ) (t p : ℤ)
    (h : ∀ i, p ∣ (H i).eval (Fin.cases t (fun j => u j + C₀.direction j*t))) :
    p ∣ C₀.eliminant.eval u := by sorry



end IntegerBoxSieve
