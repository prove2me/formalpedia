-- Prove2me | Theorems.hex_37.hex_f7.Thm_AlgebraicGeometry_Scheme_exists_eventually_isEmpty_of_isLimit
-- name    : AlgebraicGeometry.Scheme.exists_eventually_isEmpty_of_isLimit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:19.851704+00:00
-- url     : https://prove2.me/theorems/37f747a9-4900-55a4-82c9-a3f61c50a6e2
-- title:
--   An empty limit of quasi-compact schemes has an empty stage
-- statement:
--   Let $(D_i)_{i\in I}$ be a cofiltered diagram of schemes with affine transition maps and limit cone $c$ (limit $D=\lim_iD_i$), the $D_i$ quasi-compact. If the limit is empty, then some $D_i$ is empty, and so is every $D_j$ with $j\to i$.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 4.3 and Lemma 4.9 (tag 05F3), p. 5–6. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_eventually_isEmpty_of_isLimit
    {I : Type u} [Category.{u} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [IsEmpty c.pt] :
    ∃ i : I, IsEmpty (D.obj i) ∧ ∀ (j : I) (_ : j ⟶ i), IsEmpty (D.obj j) := by sorry
