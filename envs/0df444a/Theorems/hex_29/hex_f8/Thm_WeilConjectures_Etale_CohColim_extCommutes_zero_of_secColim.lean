-- Prove2me | Theorems.hex_29.hex_f8.Thm_WeilConjectures_Etale_CohColim_extCommutes_zero_of_secColim
-- name    : WeilConjectures.Etale.CohColim.extCommutes_zero_of_secColim
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:15.085352+00:00
-- url     : https://prove2.me/theorems/29f8009c-335e-5af1-b6fa-e504d14cf2ed
-- title:
--   Ext^0 out of a free sheaf commutes with a colimit when sections do
-- statement:
--   Let $(\mathcal C,J)$ be a site (objects in universe $u+1$, morphisms in $u$) with finite wide pullbacks, sheafification and Ext groups for abelian sheaves, and $c$ a cocone on a diagram $D$ of abelian sheaves over a filtered category along which the forgetful functor of abelian groups preserves colimits. If sections over an object $U$ commute with $c$ (`SecColim c U`), then $\operatorname{Ext}^0(\mathbb Z[U],-)$ commutes with $c$ in the elementwise sense of `ExtCommutes`.
-- source:
--   Auxiliary lemma of this formalization ($\operatorname{Ext}^0(\mathbb Z[U],F)=F(U)$), no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_22.Def_WeilConjectures_Etale_CohColimCech

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.CohColim
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u uK vK
variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]
  {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
  {K : Type uK} [Category.{vK} K] [IsFiltered K]
  [PreservesColimitsOfShape K (forget AddCommGrpCat.{u + 1})]
  {D : K ⥤ Sheaf J AddCommGrpCat.{u + 1}} {c : Cocone D}

theorem WeilConjectures.Etale.CohColim.extCommutes_zero_of_secColim {U : C} (hU : SecColim c U) :
    ExtCommutes (freeSheaf J U) D c 0 := by sorry
