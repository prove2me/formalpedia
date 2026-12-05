-- Prove2me | Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
-- name    : WeilConjectures.Etale.finiteFirst_isLE_first
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:13:57.321004+00:00
-- url     : https://prove2.me/theorems/02c33af6-7e90-5f13-8afb-3c45ca9cd1f0
-- title:
--   The compactly supported image of constant levels along a finite model is concentrated in degree zero
-- statement:
--   Let $i:U\to M$ be an open immersion and $r:M\to T$ finite. For every level $x$, the complex $R(i,r)_!\Lambda_{U,x}=Rr_*\,i_!\Lambda_{U,x}$ is concentrated in degrees $\le 0$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, Theorem 8.8, p. 94. Finite pushforward is exact. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_ea.hex_6a.Def_WeilConjectures_PoincareDuality_TraceFKLerayForgetCoefficients

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.finiteFirst_isLE_first (ℓ : ℕ) [Fact ℓ.Prime] {U M T : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ T) [IsFinite r] (x : ℕ) :
    ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) := by sorry
