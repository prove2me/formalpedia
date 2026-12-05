-- Prove2me | Theorems.hex_16.hex_49.Thm_WeilConjectures_Etale_exists_zero_in_constructible_family
-- name    : WeilConjectures.Etale.exists_zero_in_constructible_family
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T02:57:11.355333+00:00
-- url     : https://prove2.me/theorems/16493f29-ca13-5b82-91e7-c9cdd6a90164
-- title:
--   Vanishing at one member of a cofinal family of étale neighbourhoods
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$.
--
--   Let $K$ be algebraically closed, $B$ a noetherian finitely generated $K$-algebra with $\ell$ invertible, $W$ affine with $e$ an open immersion and $e\circ f=u$ followed by $\mathbb A^1_B\to\operatorname{Spec}B$ for an étale $u:W\to\mathbb A^1_B$, $j_0:W_0\to W$ étale with $W_0$ affine, $w_0\in W_0$ closed over the $K$-point $s$, and $a:\operatorname{Spec}K\to W_{0,\mathcal O^{sh}}$ the unique point over $w_0$. Let $(N_i)$ be a family of affine étale neighbourhoods of $a$, cofinal among all étale neighbourhoods, and $q\neq 2$. Write $J:W_{0,\mathcal O^{sh}}\to W_{\mathcal O^{sh}}$ and $n_i:N_i\to W_{0,\mathcal O^{sh}}$. If the sheaves $R^qf'_!\Lambda_{J\circ n_i}$ and $R^qf'_!\Lambda_J$ (over $B'=\mathcal O^{sh}$) are constructible torsion, then for some $i$ the map $R^qf'_!(\Lambda_{J\circ n_i}\to\Lambda_J)$ is zero.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the key step for relative curves: first over a strictly henselian base (« To begin with … »), then the factorization over $\Lambda_S$ by the base change theorem, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

theorem WeilConjectures.Etale.exists_zero_in_constructible_family (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] [IsNoetherianRing B]
    (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [Etale u] (hu : e ≫ D.f = u ≫ piA1 B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) (s : Spec (.of K) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ)
    (a : Spec (.of K) ⟶ bcW₀ D e j₀ (algebraMap B (OSh s)))
    (huq : ∀ y : bcW₀ D e j₀ (algebraMap B (OSh s)),
      pullback.fst j₀ _ y = w₀ → y = a default)
    (N : I₀ a → ANbhd a) (hcof : ∀ V : Nbhd a, ∃ i, Nonempty ((N i).1 ⟶ V))
    (q : ℕ) (hq : q ≠ 2)
    (hCS : let φ := algebraMap B (OSh s)
      ∀ i, IsConstructibleTorsion ((bcHigher D e φ q).obj
        (shriekGen ℓ ((N i).1.1.hom ≫ bcJ₀ D e j₀ φ) ν)) ∧
      IsConstructibleTorsion ((bcHigher D e φ q).obj
        (shriekGen ℓ (bcJ₀ D e j₀ φ) ν))) :
    let φ := algebraMap B (OSh s)
    ∃ i : I₀ a, (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (N i).1.1.hom ν) = 0 := by sorry
