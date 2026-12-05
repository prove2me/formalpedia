-- Prove2me | Theorems.hex_31.hex_49.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_curve_torsion
-- name    : WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_curve_torsion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:49:20.163456+00:00
-- url     : https://prove2.me/theorems/31491c1f-be2b-5aaa-b46b-eacca2edf55b
-- title:
--   Cohomological dimension of a curve for torsion sheaves prime to the characteristic
-- statement:
--   Let $k$ be algebraically closed and $X$ an integral, quasi-compact, quasi-separated curve, smooth over $k$, with $k(X)$ finite over $k(t)$, and $n\ne0$ in $k$. For every $F$ killed by $n$ whose generic restriction is finite locally constant, $H^{q+3}(X,F)=0$ for every $q$.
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
variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]
set_option maxHeartbeats 1600000
include c

theorem WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_curve_torsion [IsAlgClosed k] [CompactSpace X] [QuasiSeparatedSpace X]
    [Algebra (RatFunc k) X.functionField] [FiniteDimensional (RatFunc k) X.functionField]
    (n : ℕ) (hn : (n : k) ≠ 0) :
    ∀ F : SmallEtaleAbelianSheaf X,
      IsFiniteLocallyConstant ((smallEtalePullback (genericMap X)).obj F) →
        n • 𝟙 F = 0 → ∀ q, Subsingleton (F.H (q + 3)) := by sorry
