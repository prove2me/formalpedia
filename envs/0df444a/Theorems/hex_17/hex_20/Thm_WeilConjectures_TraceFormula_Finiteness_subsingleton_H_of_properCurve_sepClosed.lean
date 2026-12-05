-- Prove2me | Theorems.hex_17.hex_20.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_properCurve_sepClosed
-- name    : WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_properCurve_sepClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:36.580132+00:00
-- url     : https://prove2.me/theorems/17206d52-946e-5be5-af0a-9963bfdd62e8
-- title:
--   Cohomological dimension of a proper curve over a separably closed field
-- statement:
--   Let $\kappa$ be separably closed and $X$ an integral, proper, smooth, geometrically integral curve over $\kappa$, $n\ne0$ in $\kappa$ and $F$ killed by $n$ with finite locally constant generic restriction. Then $H^{q+3}(X,F)=0$ for every $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC), p. 156 ($H^q(X,F)=0$ for $q>2$, a curve over an algebraically closed field, $F$ torsion). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {κ : Type} [Field κ] [IsSepClosed κ] {X : Scheme.{0}} [IsIntegral X]
  (cκ : X ⟶ Spec (CommRingCat.of κ)) [IsProper cκ] [SmoothOfRelativeDimension 1 cκ]
  [GeometricallyIntegral cκ]
set_option maxHeartbeats 1600000
include cκ

theorem WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_properCurve_sepClosed (n : ℕ) (hn : (n : κ) ≠ 0)
    (F : SmallEtaleAbelianSheaf X)
    (hF : IsFiniteLocallyConstant ((smallEtalePullback (genericMap X)).obj F))
    (hnF : n • 𝟙 F = 0) (q : ℕ) : Subsingleton (F.H (q + 3)) := by sorry
