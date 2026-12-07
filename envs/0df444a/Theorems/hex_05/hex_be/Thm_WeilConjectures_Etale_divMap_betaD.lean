-- Prove2me | Theorems.hex_05.hex_be.Thm_WeilConjectures_Etale_divMap_betaD
-- name    : WeilConjectures.Etale.divMap_betaD
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:51:48.010509+00:00
-- url     : https://prove2.me/theorems/05be944c-8711-539c-8a48-f1068ccc2655
-- title:
--   The divisor map from $j_*\mathbb G_{m,\eta}$ to the divisor sheaf of a smooth curve over a separably closed field is compatible with transport along a semilinear isomorphism of curves
-- statement:
--   Let $Y$ and $Y'$ be integral schemes, $\theta\colon Y'\to Y$ an isomorphism, $K$ and $K'$ separably closed fields, $c\colon Y\to\operatorname{Spec}K$ and $c'\colon Y'\to\operatorname{Spec}K'$ morphisms that are smooth of relative dimension $1$, and $\rho\colon K\cong K'$ a ring isomorphism such that $c\circ\theta$ equals $c'$ followed by the morphism $\operatorname{Spec}K'\to\operatorname{Spec}K$ induced by $\rho$ ($h_{\theta c}$).
--
--   Then the divisor map `Etale.divMap c` (from `Gpush Y` to the divisor sheaf `Dq c`) followed by `Etale.betaD θ c c' ρ hθc` equals `Etale.betaGpush θ` followed by $\theta_*$ of `Etale.divMap c'`.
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_a9.hex_9a.Def_WeilConjectures_Curve_GenericFibre
import Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap
import Definitions.hex_bb.hex_d1.Def_WeilConjectures_Etale_DivisorSheafMap
import Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg
variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))
variable [IsSepClosed K] [IsSepClosed K'] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 c']

theorem WeilConjectures.Etale.divMap_betaD :
    WeilConjectures.Etale.divMap c ≫ WeilConjectures.Etale.betaD θ c c' ρ hθc = WeilConjectures.Etale.betaGpush θ ≫ (FiniteFields.Etale.smallEtalePushforward θ).map (WeilConjectures.Etale.divMap c') := by sorry
