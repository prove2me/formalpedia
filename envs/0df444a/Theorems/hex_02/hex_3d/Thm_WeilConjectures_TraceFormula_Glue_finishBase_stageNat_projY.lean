-- Prove2me | Theorems.hex_02.hex_3d.Thm_WeilConjectures_TraceFormula_Glue_finishBase_stageNat_projY
-- name    : WeilConjectures.TraceFormula.Glue.finishBase_stageNat_projY
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:52:40.90337+00:00
-- url     : https://prove2.me/theorems/023d4d3d-8fc6-51da-bf9a-a4b4df6f54b1
-- title:
--   For a proper morphism of schemes over a finite field, the isomorphisms `finishBase_stageObjectIso` are compatible with the transition maps between stages, after projection to the stage
-- statement:
--   Let $k$ be a finite field, $X$ and $Y$ schemes, $c\colon Y\to\operatorname{Spec}k$ a morphism and $g\colon X\to Y$ a proper morphism. Let $i$ be an object of `finishBase_index k` (finite Galois subextensions of the algebraic closure of $k$, opposite order) and $V$ an étale scheme over the stage $E(i)$ of the system $E=$ `finishBase_etaleSystem c`. Let $l_2$ and $l$ be objects of `Over i` and $b\colon l_2\to l$ a morphism.
--
--   Then the underlying morphism of the transition map `Etale.ProLim.stageHom i (finishBase_fibreObject c g i V) b` followed by that of `(finishBase_stageObjectIso c g i V l).hom`, and the underlying morphism of `(finishBase_stageObjectIso c g i V l₂).hom` followed by that of the base change along $g$ of `Etale.ProLim.stageHom i V b`, become equal after composing with the first projection of the base change along $g$ of the stage `stageObj i V l` and the second projection $V\times_{E(i)}E(l)\to E(l)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_d0.hex_2a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreObjects
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_16.hex_55.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageObjectIso
import Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ProLim
open WeilConjectures.TraceFormula.Glue
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g]
  (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)
  {l₂ l : Over i} (b : l₂ ⟶ l)

theorem WeilConjectures.TraceFormula.Glue.finishBase_stageNat_projY :
    ((WeilConjectures.Etale.ProLim.stageHom i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) b).left ≫
      (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l).hom.left) ≫
        pullback.fst (WeilConjectures.Etale.ProLim.stageObj i V l).hom g ≫
        pullback.snd V.hom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left =
    ((WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l₂).hom.left ≫
      ((FiniteFields.Etale.smallEtaleBaseChange g).map (WeilConjectures.Etale.ProLim.stageHom i V b)).left) ≫
        pullback.fst (WeilConjectures.Etale.ProLim.stageObj i V l).hom g ≫
        pullback.snd V.hom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left := by sorry
