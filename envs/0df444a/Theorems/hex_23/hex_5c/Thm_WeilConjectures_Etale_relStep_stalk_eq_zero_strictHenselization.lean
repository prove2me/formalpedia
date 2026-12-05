-- Prove2me | Theorems.hex_23.hex_5c.Thm_WeilConjectures_Etale_relStep_stalk_eq_zero_strictHenselization
-- name    : WeilConjectures.Etale.relStep_stalk_eq_zero_strictHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:22.531137+00:00
-- url     : https://prove2.me/theorems/235c6301-0410-5ff5-8f75-d1e30c835671
-- title:
--   Vanishing at every geometric point of the strict henselization, after shrinking
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$.
--
--   Let $K$ be perfect, $B$ a finitely generated $K$-algebra with $\ell$ invertible, $W$ affine with an étale $u:W\to\mathbb A^1_B$ as in the relative step, $j_0:W_0\to W$ étale with $W_0$ affine, $w_0\in W_0$ closed over $s$, $\nu\in\mathbb N$, and $x\in\operatorname{Spec}\mathcal O^{sh}$. Then there are an affine $U_2$ with an étale $j_2:U_2\to W_{0,\mathcal O^{sh}}$ and $u_2\in U_2$ over $w_0$ such that, for every $q\neq 2$, the stalk at the geometric point $\operatorname{Spec}\kappa(x)^{\mathrm{sep}}$ of $R^qf'_!(\Lambda_{J\circ j_2}\to\Lambda_J)$ is zero, where $J:W_{0,\mathcal O^{sh}}\to W_{\mathcal O^{sh}}$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the key step for relative curves: first over a strictly henselian base (« To begin with … »), then the factorization over $\Lambda_S$ by the base change theorem, pp. 147–148 (PDF pp. 163–164). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

set_option autoImplicit false
open WeilConjectures WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

theorem WeilConjectures.Etale.relStep_stalk_eq_zero_strictHenselization (ℓ : ℕ) [Fact ℓ.Prime]
    (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W] (u : W ⟶ Spec (.of (Polynomial B)))
    [AlgebraicGeometry.Etale u] (hu : e ≫ D.f = u ≫ piA1 B) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) (x : Spec (OSh s)) :
    ∃ (U₂ : Scheme.{0}) (j₂ : U₂ ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) (_ : AlgebraicGeometry.Etale j₂)
      (u₂ : U₂), IsAffine U₂ ∧ pullback.fst j₀ _ (j₂ u₂) = w₀ ∧
      ∀ q, q ≠ 2 → (Scheme.pointSmallEtale (geomPt _ x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) q).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j₂ ν)) = 0 := by sorry
