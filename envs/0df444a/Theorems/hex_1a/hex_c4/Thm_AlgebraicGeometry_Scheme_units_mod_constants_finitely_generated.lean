-- Prove2me | Theorems.hex_1a.hex_c4.Thm_AlgebraicGeometry_Scheme_units_mod_constants_finitely_generated
-- name    : AlgebraicGeometry.Scheme.units_mod_constants_finitely_generated
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:25.669627+00:00
-- url     : https://prove2.me/theorems/1ac4dab1-abed-560f-aae9-ce2ceaf6264d
-- title:
--   $\mathcal O(X)^\times/k^\times$ is finitely generated for an integral variety
-- statement:
--   Let $k$ be algebraically closed and $X$ an integral scheme locally of finite type over $k$. Then $\Gamma(X,\mathcal O_X)^\times/k^\times$ is a finitely generated group.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 04L5) and its proof, p. 52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_04.hex_89.Def_AlgebraicGeometry_Scheme_BoundaryUnits_BoundaryUnitsFiniteGeneration

open AlgebraicGeometry.Scheme
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.BoundaryUnits

theorem AlgebraicGeometry.Scheme.units_mod_constants_finitely_generated
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [hXint : IsIntegral X] [hf : LocallyOfFiniteType f] :
    Group.FG (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤) := by sorry
