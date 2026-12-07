-- Prove2me | Theorems.hex_23.hex_f4.Thm_WeilConjectures_Etale_ChartData_ordAt_lam
-- name    : WeilConjectures.Etale.ChartData.ordAt_lam
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:00:10.147188+00:00
-- url     : https://prove2.me/theorems/23f4c652-d3ec-5fd4-9dec-3b8c9fa393d4
-- title:
--   Transporting a chart of an integral scheme along an isomorphism preserves the order of a rational function at a point of the chart
-- statement:
--   Let $Y$ and $Y'$ be integral schemes, $\theta\colon Y'\to Y$ an isomorphism, $d$ a chart of $Y$ (`ChartData Y`), with Dedekind ring $B$ and generic fibre $L$, $\Omega$ a field, $m\colon\operatorname{Spec}\Omega\to\operatorname{Spec}B$ a morphism, and $x$ an element of $L$.
--
--   Then the order `ordAt m` for the transported chart `d.transport θ`, evaluated at the image `d.lam θ x` of $x$, equals the order `d.ordAt m x`.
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
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_a9.hex_9a.Def_WeilConjectures_Curve_GenericFibre
import Definitions.hex_1d.hex_97.Def_WeilConjectures_Etale_ChartTransport
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg
open WeilConjectures.Etale.ChartData
variable (d : WeilConjectures.Etale.ChartData Y)

theorem WeilConjectures.Etale.ChartData.ordAt_lam {Ω : Type} [Field Ω] (m : Spec (CommRingCat.of Ω) ⟶ Spec d.B) (x : d.L) :
    (d.transport θ).ordAt m (d.lam θ x) = d.ordAt m x := by sorry
