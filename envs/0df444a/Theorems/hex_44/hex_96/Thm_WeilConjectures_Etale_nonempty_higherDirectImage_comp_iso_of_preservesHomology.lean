-- Prove2me | Theorems.hex_44.hex_96.Thm_WeilConjectures_Etale_nonempty_higherDirectImage_comp_iso_of_preservesHomology
-- name    : WeilConjectures.Etale.nonempty_higherDirectImage_comp_iso_of_preservesHomology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:15.987814+00:00
-- url     : https://prove2.me/theorems/4496ee85-ebe3-5b76-9ff2-491a0686d344
-- title:
--   Higher direct images of a composite through an exact direct image
-- statement:
--   Let $\pi:Y\to X$ with $\pi_*$ exact, $p:X\to Z$, $G$ an abelian sheaf on $Y$ and $q\in\mathbb N$. Then $R^q(p\circ\pi)_*G\cong R^qp_*(\pi_*G)$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.6 (tag 0733), p. 23. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83–84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.nonempty_higherDirectImage_comp_iso_of_preservesHomology
    {X Y Z : Scheme.{0}} (π : Y ⟶ X) [(smallEtalePushforward π).PreservesHomology] (p : X ⟶ Z)
    (G : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Nonempty ((WeilConjectures.Etale.higherDirectImage (π ≫ p) q).obj G ≅
      (WeilConjectures.Etale.higherDirectImage p q).obj ((smallEtalePushforward π).obj G)) := by sorry
