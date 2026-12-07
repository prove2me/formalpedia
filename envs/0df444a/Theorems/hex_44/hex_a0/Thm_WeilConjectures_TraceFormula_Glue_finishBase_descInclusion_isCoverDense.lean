-- Prove2me | Theorems.hex_44.hex_a0.Thm_WeilConjectures_TraceFormula_Glue_finishBase_descInclusion_isCoverDense
-- name    : WeilConjectures.TraceFormula.Glue.finishBase_descInclusion_isCoverDense
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:52:33.189867+00:00
-- url     : https://prove2.me/theorems/44a0ce82-d107-5ad0-99dc-ac2652dee80b
-- title:
--   For an affine scheme over a finite field, the étale objects of the geometric fibre descended from finite stages form a cover-dense subcategory of its small étale site
-- statement:
--   Let $k$ be a finite field, $Y$ an affine scheme and $c\colon Y\to\operatorname{Spec}k$ a morphism.
--
--   Then the inclusion functor `finishBase_descInclusion c`, from the full subcategory of descended objects `Etale.ProLim.descB (finishBase_geometricCone c)` into the étale schemes over the geometric fibre `Etale.geom c`, is cover-dense (`Functor.IsCoverDense`) for the small étale topology of `Etale.geom c`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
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
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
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
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_02.hex_51.Def_WeilConjectures_Etale_ProLimitCartan
import Definitions.hex_b0.hex_87.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseDescBasisDensity
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
set_option autoImplicit false

set_option Elab.async false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ProLim
open WeilConjectures.TraceFormula.Glue
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Finite k] {Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) [IsAffine Y]

theorem WeilConjectures.TraceFormula.Glue.finishBase_descInclusion_isCoverDense :
    (WeilConjectures.TraceFormula.Glue.finishBase_descInclusion c).IsCoverDense (Scheme.smallEtaleTopology (WeilConjectures.Etale.geom c)) := by sorry
