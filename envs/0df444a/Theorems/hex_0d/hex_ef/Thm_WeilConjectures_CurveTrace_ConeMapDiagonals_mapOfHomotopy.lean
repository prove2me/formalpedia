-- Prove2me | Theorems.hex_0d.hex_ef.Thm_WeilConjectures_CurveTrace_ConeMapDiagonals_mapOfHomotopy
-- name    : WeilConjectures.CurveTrace.ConeMapDiagonals.mapOfHomotopy
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:51:43.874652+00:00
-- url     : https://prove2.me/theorems/0def58d0-75a0-5f64-9a1a-cdcf30b5c3ab
-- title:
--   The map of mapping cones induced by a homotopy has the expected diagonal components
-- statement:
--   Let $f:K_1\to L_1$, $g:K_2\to L_2$ be maps of cochain complexes in an abelian category, $a:K_1\to K_2$, $b:L_1\to L_2$, and $H$ a homotopy between $fb$ and $ag$. The induced map of mapping cones `mappingCone.mapOfHomotopy H` has diagonal components $a$ and $b$ (`ConeMapDiagonals`).
-- source:
--   Auxiliary lemma of this formalization (homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_86.hex_0e.Def_WeilConjectures_CurveTrace_PerfectConeMapDiagonals

open WeilConjectures
open WeilConjectures.CurveTrace
open ConeMapDiagonals
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]
variable {K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex C ℤ}
  {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂} {h : K₃ ⟶ L₃}

theorem WeilConjectures.CurveTrace.ConeMapDiagonals.mapOfHomotopy {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}
    (H : Homotopy (f ≫ b) (a ≫ g)) :
    ConeMapDiagonals f g (mappingCone.mapOfHomotopy H) a b := by sorry
