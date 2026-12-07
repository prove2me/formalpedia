-- Prove2me | Theorems.hex_1e.hex_34.Thm_WeilConjectures_CurveTrace_exists_finiteFrameCover
-- name    : WeilConjectures.CurveTrace.exists_finiteFrameCover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:59:18.258134+00:00
-- url     : https://prove2.me/theorems/1e341226-644c-53ba-a2da-08aad9107fa4
-- title:
--   A finite locally constant abelian sheaf on a connected Noetherian scheme admits a finite frame cover with values in a finite abelian group
-- statement:
--   Let $X$ be a Noetherian scheme whose underlying space is connected, and $L$ an abelian sheaf on its small étale site that is finite locally constant (`IsFiniteLocallyConstant`).
--
--   Then there are a finite abelian group $M$ (in `Type`) and a finite frame cover of $L$ with values in $M$ (`FiniteFrameCover L M` is nonempty).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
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
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale
open WeilConjectures.Etale.Torsor
open WeilConjectures.Etale.LocConstU
open WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.CurveTrace.exists_finiteFrameCover {X : Scheme.{0}} [IsNoetherian X] [ConnectedSpace X]
    {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (hL : FiniteFields.Etale.IsFiniteLocallyConstant L) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Finite M), Nonempty (WeilConjectures.CurveTrace.FiniteFrameCover L M) := by sorry
