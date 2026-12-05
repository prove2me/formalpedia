-- Prove2me | Theorems.hex_3c.hex_39.Thm_WeilConjectures_Etale_relStepConclusionAt_strictHenselization
-- name    : WeilConjectures.Etale.relStepConclusionAt_strictHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T04:20:58.036829+00:00
-- url     : https://prove2.me/theorems/3c393bcf-e1fc-5540-b858-40e45bd69d88
-- title:
--   The relative step over the strict henselization of an algebraic point
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$).
--
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $B$ a finitely generated $K$-algebra, $e:W\to X$ an open immersion with $W$ affine and an étale $u:W\to\mathbb A^1_B$ with $f\circ e=\mathrm{pr}\circ u$ and $\pi\circ e$ the standard chart of $u$, $j_0:W_0\to W$ étale with $W_0$ affine, $w_0\in W_0$ a closed point lying over a $K$-point $s$ of $\operatorname{Spec}B$, and $\nu\in\mathbb N$. Then `RelStepConclusionAt` holds at $w_0$ for the base change to the strict henselization $\mathcal O^{sh}$ of $B$ at $s$: there are an affine $U_2$ with an étale $j_2:U_2\to W_{0,\mathcal O^{sh}}$ and a point of $U_2$ over $w_0$ such that, with $J:W_{0,\mathcal O^{sh}}\to W_{\mathcal O^{sh}}$, the map $R^qf'_!(\Lambda_{J\circ j_2}\to\Lambda_J)$ is zero for $q\neq 2$ and, for $q=2$, factors through the constant sheaf $\Lambda$ on $\operatorname{Spec}\mathcal O^{sh}$ with a monomorphism as second factor.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the key step for relative curves: first over a strictly henselian base (« To begin with … »), then the factorization over $\Lambda_S$ by the base change theorem, pp. 147–148 (PDF pp. 163–164). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

theorem WeilConjectures.Etale.relStepConclusionAt_strictHenselization (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : (ℓ : K) ≠ 0) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [Etale u]
    (hu : e ≫ D.f = u ≫ piA1 B) (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) (s : Spec (.of K) ⟶ Spec (.of B))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = 𝟙 _)
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) :
    RelStepConclusionAt ℓ D e j₀ (algebraMap B (OSh s)) ν w₀ := by sorry
