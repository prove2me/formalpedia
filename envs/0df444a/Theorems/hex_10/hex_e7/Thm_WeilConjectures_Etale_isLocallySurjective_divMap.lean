-- Prove2me | Theorems.hex_10.hex_e7.Thm_WeilConjectures_Etale_isLocallySurjective_divMap
-- name    : WeilConjectures.Etale.isLocallySurjective_divMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:26.674195+00:00
-- url     : https://prove2.me/theorems/10e7442f-9720-5036-896d-b99e5ea9e56a
-- title:
--   The divisor map of a smooth curve is locally surjective
-- statement:
--   Let $k$ be a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ separably closed. The divisor map from $j_*\mathbb G_{m,\eta}$ (with $j:\operatorname{Spec}K(X)\to X$) to the étale divisor sheaf is locally surjective as a morphism of presheaves for the étale topology of $X$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} [IsIntegral X]
variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]
attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg
include c

theorem WeilConjectures.Etale.isLocallySurjective_divMap :
    Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (divMap c).hom := by sorry
