-- Prove2me | Theorems.hex_18.hex_ba.Thm_WeilConjectures_Etale_exists_local_lift
-- name    : WeilConjectures.Etale.exists_local_lift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:11.173873+00:00
-- url     : https://prove2.me/theorems/18ba97c4-7d35-5383-8e6d-fddb33051529
-- title:
--   Local surjectivity of the divisor map on a chart
-- statement:
--   Let $k$ be a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ separably closed. A chart datum $d$ consists of a nonempty affine open $U\subseteq X$ and an étale ring map $\Gamma(X,U)\to B$ with $B$ a Dedekind domain; $L_d=K(X)\otimes_{\Gamma(X,U)}B$ is its fraction field. For every section $\varphi$ of the étale divisor sheaf over the chart $d$ and every prime ideal $P$ of $B$, there is $s\in B$, $s\ne 0$, $s\notin P$, and a section $y$ of $j_*\mathbb G_{m,\eta}$ over the localized chart $B[1/s]$ whose divisor is the restriction of $\varphi$ to that chart.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_17.Def_WeilConjectures_Etale_DivisorEpi

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} [IsIntegral X]
variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]
attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

theorem WeilConjectures.Etale.exists_local_lift (d : ChartData X) (φ' : ToType ((Dq c).obj.obj (op d.obj)))
    (P : Ideal d.B) [hP : P.IsPrime] :
    ∃ (s : d.B) (hs : s ≠ 0), s ∉ P ∧
      ∃ y : ToType ((Gpush X).obj.obj (op (d.away hs).obj)),
        (divMap c).hom.app (op (d.away hs).obj) y = (Dq c).obj.map (d.awayMap hs).op φ' := by sorry
