-- Prove2me | Theorems.hex_36.hex_39.Thm_WeilConjectures_Etale_relStep_image2_stable_strictHenselization
-- name    : WeilConjectures.Etale.relStep_image2_stable_strictHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T04:21:14.301482+00:00
-- url     : https://prove2.me/theorems/36392d9a-0ae3-5e33-b92f-1ccca5c0b18c
-- title:
--   The image of the degree-two generator map is stable over the strict henselization
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$.
--
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $B$ a finitely generated $K$-algebra, $W$ affine with an étale $u:W\to\mathbb A^1_B$ such that $f\circ e=\mathrm{pr}\circ u$ and $\pi\circ e$ is $u$ followed by $\mathbb A^1_B\subset\mathbb P^1_B$, $j_0:W_0\to W$ étale with $W_0$ affine, $w_0\in W_0$ closed over a $K$-point $s$ of $\operatorname{Spec}B$, and $J:W_{0,\mathcal O^{sh}}\to W_{\mathcal O^{sh}}$. There are $\tau:R^2f'_!\Lambda_J\to\Lambda$ (constant sheaf on $\operatorname{Spec}\mathcal O^{sh}$), an affine $U_0$ with an étale $j:U_0\to W_{0,\mathcal O^{sh}}$ and a point over $w_0$, such that for every affine $U$ with an étale $j'=j\circ k$ ($k:U\to U_0$) having a point over $w_0$, with $m=R^2f'_!(\Lambda_{J\circ j'}\to\Lambda_J)$: $\operatorname{im}(m)\to\Lambda$ (through $\tau$) is an isomorphism, $\tau\circ m$ is an epimorphism, and $m=\beta\circ\tau\circ m$ for a monomorphism $\beta:\Lambda\to R^2f'_!\Lambda_J$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

theorem WeilConjectures.Etale.relStep_image2_stable_strictHenselization (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : (ℓ : K) ≠ 0) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [Etale u]
    (hu : e ≫ D.f = u ≫ piA1 B) (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) (s : Spec (.of K) ⟶ Spec (.of B))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = 𝟙 _)
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) :
    let φ := algebraMap B (OSh s)
    let X := bcW₀ D e j₀ φ
    let J := bcJ₀ D e j₀ φ
    let F := bcHigher D e φ 2
    let A := const (Spec (OSh s)) (Lam.{0} ℓ ν)
    ∃ (τ : F.obj (shriekGen ℓ J ν) ⟶ A)
      (U₀ : Scheme.{0}) (j : U₀ ⟶ X) (_ : Etale j) (y₀ : U₀),
      IsAffine U₀ ∧ pullback.fst j₀ _ (j y₀) = w₀ ∧
      ∀ {U : Scheme.{0}} (j' : U ⟶ X) [Etale j'] [IsAffine U] (y : U),
        pullback.fst j₀ _ (j' y) = w₀ → ∀ (k : U ⟶ U₀), k ≫ j = j' →
        let m := F.map (shriekGenMap ℓ J j' ν)
        IsIso (Limits.image.ι m ≫ τ) ∧
          ∃ β : A ⟶ F.obj (shriekGen ℓ J ν),
            Epi (m ≫ τ) ∧ Mono β ∧ (m ≫ τ) ≫ β = m := by sorry
