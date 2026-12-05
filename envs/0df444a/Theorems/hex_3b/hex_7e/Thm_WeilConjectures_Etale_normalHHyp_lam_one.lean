-- Prove2me | Theorems.hex_3b.hex_7e.Thm_WeilConjectures_Etale_normalHHyp_lam_one
-- name    : WeilConjectures.Etale.normalHHyp_lam_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:07.939775+00:00
-- url     : https://prove2.me/theorems/3b7e402e-bd69-5049-9113-b28e88d32903
-- title:
--   $H^1$ of the henselized affine line over a separably closed field vanishes
-- statement:
--   For every prime $\ell$ and $\nu$, `NormalHHyp` holds for $n=\ell^{\nu+1}$, $\Lambda=\mathbb Z/\ell^{\nu+1}$ and $v=1$: under the hypotheses of `NormalHHyp`, $H^1\big(\operatorname{Spec}(A'\{t\}\otimes_{A'}K),\mathbb Z/\ell^{\nu+1}\big)$ has at most one element.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Section 2, reduction of the local acyclicity in degree one to Propositions 2.2 and 2.3, pp. 58–60 (PDF pp. 63–65). P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.2 and its proof, pp. 59–59 (PDF pp. 64–64). P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.3 and the proof of 2.3.3, pp. 60–61 (PDF pp. 65–66). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_be.hex_f7.Def_WeilConjectures_Etale_SubsingletonOriginOfNormalDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.normalHHyp_lam_one (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) :
    NormalHHyp (ℓ ^ (ν + 1)) (Lam.{0} ℓ ν) 1 := by sorry
