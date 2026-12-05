-- Prove2me | Theorems.hex_30.hex_d9.Thm_WeilConjectures_CurveTrace_Nonreduced_component_generic_length_ne_top
-- name    : WeilConjectures.CurveTrace.Nonreduced.component_generic_length_ne_top
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:44.649617+00:00
-- url     : https://prove2.me/theorems/30d9a9b9-7707-52e3-bb9c-9c2b0fa060f9
-- title:
--   The local ring at the generic point of an irreducible component has finite length
-- statement:
--   Let $X$ be locally Noetherian and $i$ an irreducible component with generic point $\eta$. The length of $\mathcal O_{X,\eta}$ as a module over itself is finite.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.60.5 (tag 00KH), p. 141. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem WeilConjectures.CurveTrace.Nonreduced.component_generic_length_ne_top (X : Scheme.{0}) [IsLocallyNoetherian X]
    (i : irreducibleComponents X) :
    Module.length (X.presheaf.stalk i.property.1.genericPoint)
      (X.presheaf.stalk i.property.1.genericPoint) ≠ ⊤ := by sorry
