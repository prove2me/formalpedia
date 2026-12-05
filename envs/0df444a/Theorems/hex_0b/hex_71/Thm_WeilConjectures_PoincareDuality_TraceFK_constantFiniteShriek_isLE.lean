-- Prove2me | Theorems.hex_0b.hex_71.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteShriek_isLE
-- name    : WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isLE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:05:40.117159+00:00
-- url     : https://prove2.me/theorems/0b71d35f-1f40-501c-8f9d-e68ec25d89dd
-- title:
--   Constant finite pushforwards are bounded above
-- statement:
--   For $i$ open and $r$ finite, $Rr_*i_!\Lambda_\nu$ is concentrated in degrees $\le0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isLE (ℓ : ℕ) [Fact ℓ.Prime]
    {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] :
    ∀ ν : ℕ, ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r).obj ν).IsLE 0 := by sorry
