-- Prove2me | Theorems.hex_33.hex_72.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_curve
-- name    : WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_curve
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:49:19.492091+00:00
-- url     : https://prove2.me/theorems/3372e286-7924-5373-8c19-d12ae037a457
-- title:
--   Cohomological dimension of a curve for ℓ-torsion sheaves generically locally constant
-- statement:
--   Let $k$ be algebraically closed and $X$ an integral, quasi-compact, quasi-separated scheme, smooth of relative dimension 1 over $k$, with a finite extension $k(t)\subset k(X)$; let $\ell$ be a prime with a primitive $\ell$-th root of unity in $k(X)$. If $F$ is killed by $\ell$ and its restriction to the generic point is finite locally constant, then $H^{q+3}(X,F)=0$ for every $q$.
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

theorem WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_curve [IsAlgClosed k] [CompactSpace X] [QuasiSeparatedSpace X]
    [Algebra (RatFunc k) X.functionField] [FiniteDimensional (RatFunc k) X.functionField]
    (ℓ : ℕ) [Fact ℓ.Prime] {ζ : X.functionField} (hζ : IsPrimitiveRoot ζ ℓ)
    (F : SmallEtaleAbelianSheaf X)
    (hF : IsFiniteLocallyConstant ((smallEtalePullback (genericMap X)).obj F))
    (hℓ : ℓ • 𝟙 F = 0) (q : ℕ) : Subsingleton (F.H (q + 3)) := by sorry
