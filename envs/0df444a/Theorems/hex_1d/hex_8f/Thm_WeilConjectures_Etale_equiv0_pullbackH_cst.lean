-- Prove2me | Theorems.hex_1d.hex_8f.Thm_WeilConjectures_Etale_equiv0_pullbackH_cst
-- name    : WeilConjectures.Etale.equiv0_pullbackH_cst
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:00:19.036998+00:00
-- url     : https://prove2.me/theorems/1d8f5b80-8e90-5276-b280-9ac5db1c8feb
-- title:
--   Pullback in degree $0$ étale cohomology of a constant sheaf sends the class of a constant global section to the class of the same constant
-- statement:
--   Let $A$ be an abelian group, $Y$ and $Y'$ schemes, $g\colon Y'\to Y$ a morphism, $e$ an element of the degree-$0$ cohomology of the constant sheaf $\underline A_Y$ on the small étale site, and $a\in A$. Suppose that $e$ corresponds, under the identification `Sheaf.H.equiv₀` of $H^0$ with sections over the terminal object, to the constant section `Etale.cst A` with value $a$.
--
--   Then the pullback `Etale.pullbackH g A 0 e` in $H^0$ of $\underline A_{Y'}$ corresponds, under the same identification for $Y'$, to the constant section with value $a$.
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
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (A : Ab.{1})
variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

theorem WeilConjectures.Etale.equiv0_pullbackH_cst (e : (WeilConjectures.Etale.const Y A).H 0) (a : A)
    (he : Sheaf.H.equiv₀ _ terminalIsTerminal e = WeilConjectures.Etale.cst A (⊤_ _) a) :
    Sheaf.H.equiv₀ _ (WeilConjectures.Etale.termIsTerminal Y') (WeilConjectures.Etale.pullbackH g A 0 e) = WeilConjectures.Etale.cst A (WeilConjectures.Etale.termObj Y') a := by sorry
