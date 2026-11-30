-- Prove2me | Theorems.hex_30.hex_c8.Thm_OpenProblems_QEDE003_trinomial_parameter_exists
-- name    : OpenProblems.QEDE003.trinomial_parameter_exists
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-29T01:28:03.103461+00:00
-- url     : https://prove2.me/theorems/30c8863a-f2e0-57fe-9694-19bba5f43616
-- title:
--   QED-E003: good trinomial parameter exists
-- statement:
--   Let $n \ge 3$. Define
--   $$p(w)=n(w+\lambda)^{n-1}-n\lambda^{n-1},\qquad c=-p(1),\qquad \kappa=\frac{p'(1)}{c}.$$
--   There exists a complex number $\lambda$ satisfying
--   $$(1+\lambda)^n-\lambda^n-n\lambda^{n-1}=0$$
--   for which $c\neq 0$ and $\kappa\neq -2$.
--
--   The equation is exactly the condition that the antiderivative $q$ of $wp'(w)/c$ with $q(0)=0$ also satisfies $q(1)=-1$, which makes the weighted lift polynomial. The two nonvanishing conditions ensure that the determinant normalization is nonzero and that the coefficient $a=-(1+\kappa)/(2+\kappa)$ of the lift is defined. This is the parameter-existence step of the explicit trinomial construction.
-- source:
--   algal/jacobianfun, RESEARCH.md, Sections 3 and 5 (https://raw.githubusercontent.com/algal/jacobianfun/main/RESEARCH.md); QED-E003, https://floration.github.io/QED/#QED-E003

import Mathlib
import Definitions.hex_12.hex_61.Def_QED_E003
import Definitions.hex_7c.hex_db.Def_QED_E003_TrinomialModel
import Definitions.hex_08.hex_96.Def_QED_E003_KellerLift

namespace OpenProblems.QEDE003
theorem trinomial_parameter_exists (n : ℕ) (hn : 3 ≤ n) :
    ∃ lam : ℂ, GoodLambda n lam := by sorry
end OpenProblems.QEDE003
