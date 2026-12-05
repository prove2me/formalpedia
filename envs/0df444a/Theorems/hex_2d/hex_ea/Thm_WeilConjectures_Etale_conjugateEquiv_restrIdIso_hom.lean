-- Prove2me | Theorems.hex_2d.hex_ea.Thm_WeilConjectures_Etale_conjugateEquiv_restrIdIso_hom
-- name    : WeilConjectures.Etale.conjugateEquiv_restrIdIso_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:21.845944+00:00
-- url     : https://prove2.me/theorems/2dea20d2-63f4-518b-957a-f68c13222ffa
-- title:
--   The identification $1^*\cong\mathrm{id}$ is conjugate to $1_*\cong\mathrm{id}$
-- statement:
--   For a scheme $X$, the conjugate of $1_X^*\cong\mathrm{id}$, along the identity adjunction and $1_X^*\dashv 1_{X*}$, is the inverse of $1_{X*}\cong\mathrm{id}$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38 (transformations of left adjoints and of right adjoints correspond); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.conjugateEquiv_restrIdIso_hom (X : Scheme.{0}) :
    conjugateEquiv Adjunction.id (restrAdj (𝟙 X)) (restrIdIso X).hom =
      (smallEtalePushforwardId X).inv := by sorry
