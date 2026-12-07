-- Prove2me | Theorems.hex_13.hex_eb.Thm_WeilConjectures_Etale_exists_equiv0_eq_cst
-- name    : WeilConjectures.Etale.exists_equiv0_eq_cst
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:00:12.66065+00:00
-- url     : https://prove2.me/theorems/13eb7d1f-8c29-519c-88e0-e56df21e3431
-- title:
--   On a scheme with preconnected underlying space, every class in degree $0$ étale cohomology of a constant sheaf is the class of a constant section
-- statement:
--   Let $A$ be an abelian group, $X$ a scheme whose underlying space is preconnected, and $e$ an element of the degree-$0$ cohomology of the constant sheaf $\underline A_X$ on the small étale site.
--
--   Then there is $a\in A$ such that $e$ corresponds, under the identification `Sheaf.H.equiv₀` of $H^0$ with sections over the terminal object, to the constant section `Etale.cst A` with value $a$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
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
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_46.hex_2f.Def_WeilConjectures_Etale_PullbackH0
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (A : Ab.{1})
variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

theorem WeilConjectures.Etale.exists_equiv0_eq_cst {X : Scheme.{0}} [PreconnectedSpace X] (e : (WeilConjectures.Etale.const X A).H 0) :
    ∃ a, Sheaf.H.equiv₀ _ terminalIsTerminal e = WeilConjectures.Etale.cst A (⊤_ _) a := by sorry
