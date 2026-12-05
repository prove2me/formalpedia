-- Prove2me | Theorems.hex_3c.hex_52.Thm_WeilConjectures_Etale_isAlgOver_baseK_algPt
-- name    : WeilConjectures.Etale.isAlgOver_baseK_algPt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:33:04.383157+00:00
-- url     : https://prove2.me/theorems/3c525bcf-14c4-5bab-b812-f98149487103
-- title:
--   The algebraic geometric point at a point is algebraic over its residue field
-- statement:
--   Let $O$ be a commutative ring and $x\in\operatorname{Spec}O$, with the geometric point $\operatorname{Spec}\overline{\kappa(x)}\to\operatorname{Spec}O$ ($\overline{\kappa(x)}$ an algebraic closure of the residue field). Then the field $\overline{\kappa(x)}$ is algebraic over the image of the base ring map of this point (`IsAlgOver (baseK _)`).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.17 (tag 00GQ), p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry WeilConjectures.Etale
open WeilConjectures.PoincareDuality.AcycLocal (baseK IsAlgOver)

theorem WeilConjectures.Etale.isAlgOver_baseK_algPt {O : Type} [CommRing O] (x : Spec (.of O)) :
    IsAlgOver (baseK (algPt (Spec (.of O)) x)).hom := by sorry
