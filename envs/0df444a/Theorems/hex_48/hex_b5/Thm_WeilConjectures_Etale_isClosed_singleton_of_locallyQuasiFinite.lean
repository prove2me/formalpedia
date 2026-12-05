-- Prove2me | Theorems.hex_48.hex_b5.Thm_WeilConjectures_Etale_isClosed_singleton_of_locallyQuasiFinite
-- name    : WeilConjectures.Etale.isClosed_singleton_of_locallyQuasiFinite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:20.426162+00:00
-- url     : https://prove2.me/theorems/48b54cc6-ba9b-549e-a30c-aca8f7824e79
-- title:
--   A point over a closed point along a locally quasi-finite morphism is closed
-- statement:
--   Let $g:X\to Y$ be locally quasi-finite and $y\in X$ with $g(y)$ a closed point. Then $y$ is a closed point of $X$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.21.3 (tag 01TF), p. 36, and Lemma 29.16.8 (tag 01TB), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.isClosed_singleton_of_locallyQuasiFinite {X Y : Scheme.{0}} (g : X ⟶ Y) [LocallyQuasiFinite g] (y : X)
    (hy : IsClosed ({g y} : Set Y)) : IsClosed ({y} : Set X) := by sorry
