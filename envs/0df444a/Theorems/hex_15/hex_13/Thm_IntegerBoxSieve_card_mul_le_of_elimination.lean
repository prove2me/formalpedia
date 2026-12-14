-- Prove2me | Theorems.hex_15.hex_13.Thm_IntegerBoxSieve_card_mul_le_of_elimination
-- name    : IntegerBoxSieve.card_mul_le_of_elimination
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:52:30.637311+00:00
-- url     : https://prove2.me/theorems/151351c3-bb80-5fc3-a3d0-6e0a8229bf00
-- title:
--   Finite-field count from an eliminant
-- statement:
--   Let K be a finite field, E a nonzero polynomial in n variables, and A a univariate polynomial with coefficients in K[x₁,…,xₙ] whose leading coefficient is nonzero at every base assignment. If every (u,t) in a finite set B satisfies E(u)=0 and A_u(t)=0, then |B||K|≤deg_total(E) deg(A)|K|^n.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/FiniteFieldElimination.lean#L13-L53

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace IntegerBoxSieve

open MvPolynomial

/-- Counting in two stages gives a codimension-two bound. A bad point
must first lie above a zero of the eliminant and then be a root of the
specialized univariate polynomial. -/
theorem card_mul_le_of_elimination {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (E : MvPolynomial (Fin n) K) (hE : E ≠ 0)
    (A : Polynomial (MvPolynomial (Fin n) K))
    (hA : ∀ u : Fin n → K, A.leadingCoeff.eval u ≠ 0)
    (bad : Finset ((Fin n → K) × K))
    (hbad : ∀ z ∈ bad, E.eval z.1 = 0 ∧ (A.map (eval z.1)).eval z.2 = 0) :
    bad.card * Fintype.card K ≤ E.totalDegree * A.natDegree * Fintype.card K^n := by sorry

end IntegerBoxSieve
