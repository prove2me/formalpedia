-- Prove2me | Theorems.hex_0b.hex_e8.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_pushforward_lcc
-- name    : WeilConjectures.TraceFormula.Finiteness.subsingleton_H_pushforward_lcc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:49:20.190361+00:00
-- url     : https://prove2.me/theorems/0be84a9f-6819-5ea8-b65c-2f93dfb474cf
-- title:
--   Cohomology of the pushforward of a locally constant sheaf from the generic point
-- statement:
--   Let $X$ be an integral, quasi-compact, quasi-separated curve, smooth over an algebraically closed $k$ with $k(X)$ finite over $k(t)$, $\ell$ a prime with a primitive $\ell$-th root of unity in $k(X)$, and $N$ a finite locally constant sheaf on $\operatorname{Spec}k(X)$ killed by $\ell$. Then $H^{q+3}(X,\eta_*N)=0$ for every $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC), p. 156 ($H^q(X,F)=0$ for $q>2$, a curve over an algebraically closed field, $F$ torsion). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 67.12 (tag 03RG), p. 109 ($H^q(\operatorname{Spec}K,\mathbb G_m)=0$ for $q\ge1$, $K$ of transcendence degree 1 over an algebraically closed field). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian TensorProduct
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X]
variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
variable [IsAlgClosed k] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]
variable (ℓ : ℕ) [Fact ℓ.Prime] {ζ : X.functionField} (hζ : IsPrimitiveRoot ζ ℓ)
attribute [local instance] Ext.subsingleton_of_injective
set_option maxHeartbeats 1600000
include c hζ

theorem WeilConjectures.TraceFormula.Finiteness.subsingleton_H_pushforward_lcc [CompactSpace X] [QuasiSeparatedSpace X]
    (N : SmallEtaleAbelianSheaf (Spec X.functionField)) (hN : IsFiniteLocallyConstant N)
    (hℓ : ℓ • 𝟙 N = 0) (q : ℕ) :
    Subsingleton (((smallEtalePushforward (genericMap X)).obj N).H (q + 3)) := by sorry
