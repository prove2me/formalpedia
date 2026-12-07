-- Prove2me | Theorems.hex_34.hex_6c.Thm_WeilConjectures_TraceFormula_Glue_higherBC_eq_rawLanMate
-- name    : WeilConjectures.TraceFormula.Glue.higherBC_eq_rawLanMate
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:08:02.080076+00:00
-- url     : https://prove2.me/theorems/346c093d-3653-5429-bd02-899776564052
-- title:
--   The base change morphism of higher direct images for a cartesian square of schemes is the sheafification of the mate `rawLan_relHMate` on relative Ext presheaves
-- statement:
--   Let $X$, $Y$, $X_b$, $Y_b$ be schemes (in a universe $u$), and $f\colon X\to Y$, $p\colon Y_b\to Y$, $f_b\colon X_b\to Y_b$, $P\colon X_b\to X$ morphisms forming a cartesian square $H$ (`IsPullback P fb f p`). Let $q$ be a natural number and $G$ an abelian sheaf on the small étale site of $X$.
--
--   Then the base change morphism `Etale.higherDirectImageBaseChange H q G`$\colon p^*R^qf_*G\to R^qf_{b*}P^*G$ equals the component at the presheaf `Etale.relHPre f q G` of the isomorphism `rawLanSheafifyIso p` (between sheafification followed by $p^*$ and left Kan extension along base change by $p$ followed by sheafification), followed by the sheafification of `rawLan_relHMate H q G`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_0c.hex_6e.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanHigherBC
import Definitions.hex_10.hex_f7.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanIso
set_option autoImplicit false

set_option Elab.async false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Glue
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y Xb Yb : Scheme.{u}} {f : X ⟶ Y} {p : Yb ⟶ Y}
  {fb : Xb ⟶ Yb} {P : Xb ⟶ X} (H : IsPullback P fb f p)

theorem WeilConjectures.TraceFormula.Glue.higherBC_eq_rawLanMate (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    WeilConjectures.Etale.higherDirectImageBaseChange H q G =
      (WeilConjectures.TraceFormula.Glue.rawLanSheafifyIso p).hom.app (WeilConjectures.Etale.relHPre f q G) ≫
        (presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}).map
          (WeilConjectures.TraceFormula.Glue.rawLan_relHMate H q G) := by sorry
