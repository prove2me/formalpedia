-- Prove2me | Theorems.hex_25.hex_3d.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_chart_surjective
-- name    : WeilConjectures.PoincareDuality.FundSucc.exists_chart_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:01:05.889491+00:00
-- url     : https://prove2.me/theorems/253d18ea-216f-5d67-b912-86d3c80d5789
-- title:
--   Algebras of finite type are quotients of polynomial charts
-- statement:
--   A $K$-algebra $B$ of finite type is a quotient of a standard affine chart of projective space over $K$, compatibly with $K$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ee.hex_be.Def_WeilConjectures_Betti_ProjCharts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial FiniteFields.Betti FiniteFields.Betti.ProjCharts
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.PoincareDuality.FundSucc.exists_chart_surjective {K B : Type} [Field K] [CommRing B] (σ : K →+* B)
    (hσ : σ.FiniteType) :
    ∃ (m : ℕ) (ψ : Chart K m 0 →+* B), Function.Surjective ψ ∧ ψ.comp (chartBase K m 0) = σ := by sorry
