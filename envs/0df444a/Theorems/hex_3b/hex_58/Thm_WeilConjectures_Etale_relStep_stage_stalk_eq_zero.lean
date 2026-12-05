-- Prove2me | Theorems.hex_3b.hex_58.Thm_WeilConjectures_Etale_relStep_stage_stalk_eq_zero
-- name    : WeilConjectures.Etale.relStep_stage_stalk_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:25.485447+00:00
-- url     : https://prove2.me/theorems/3b58a0a6-3f5e-5b67-92ee-8d4de46ac9b7
-- title:
--   Vanishing of stalks at a finite stage from vanishing on geometric fibres
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$).
--
--   Let $K$ be perfect, $B$ a finitely generated $K$-algebra with $\ell$ invertible, $W$, $u$, $j_0$, $W_0$ as in the relative step, $\varphi_l:B\to B_l$ étale, $\varphi_O:B\to O$, $v:\operatorname{Spec}O\to\operatorname{Spec}B_l$, $t:\operatorname{Spec}\Omega\to\operatorname{Spec}O$ with $\Omega$ algebraically closed and every element of $\Omega$ is a root of a nonzero polynomial with coefficients in (the image of) $B$ (through $B_l$). Let $W_{0,O}\to W_{0,B_l}$ be a map making a cartesian square over $v$, $g:V\to W_{0,B_l}$ étale with $V$ affine and $U_2=V\times_{W_{0,B_l}}W_{0,O}$. If the restriction maps $H^{v'}\big((W_{0,O})_t,\Lambda\big)\to H^{v'}\big((U_2)_t,\Lambda\big)$ on geometric fibres at $t$ vanish for $1\le v'\le 2$, then for every $q\neq 2$ the stalk at $v\circ t$ of $R^qf_{B_l!}(\Lambda_{J\circ g}\to\Lambda_J)$ is zero, where $J:W_{0,B_l}\to W_{B_l}$.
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
open WeilConjectures.PoincareDuality.AcycLocal (piA1 fibMap)

theorem WeilConjectures.Etale.relStep_stage_stalk_eq_zero (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K]
    [PerfectField K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B))
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [AlgebraicGeometry.Etale u] (hu : e ≫ D.f = u ≫ piA1 B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] {Bl O : Type} [CommRing Bl]
    [CommRing O] (φl : B →+* Bl) (hφl : φl.Etale) (φO : B →+* O) (v : Spec (.of O) ⟶ Spec (.of Bl))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of O))
    (hs : ∀ y : Ω, ∃ p : Polynomial Bl, p.map (Spec.preimage (t ≫ v)).hom ≠ 0 ∧
      (p.map (Spec.preimage (t ≫ v)).hom).eval y = 0)
    {iW₀ : bcW₀ D e j₀ φO ⟶ bcW₀ D e j₀ φl}
    (hw : IsPullback iW₀ (bcPi D e j₀ φO)
      (bcJ₀ D e j₀ φl ≫ bcE D e φl ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) v)
    {V U₂ : Scheme.{0}} (g : V ⟶ bcW₀ D e j₀ φl) [AlgebraicGeometry.Etale g] [IsAffine V]
    (j₂ : U₂ ⟶ bcW₀ D e j₀ φO) {x₂ : U₂ ⟶ V} (hH : IsPullback x₂ j₂ g iW₀) (ν : ℕ)
    (hres : ∀ v', 1 ≤ v' → v' ≤ 2 → ∀ y,
      pullbackH (fibMap t (bcPi D e j₀ φO) j₂) (Lam.{0} ℓ ν) v' y = 0) :
    ∀ q, q ≠ 2 → (Scheme.pointSmallEtale (t ≫ v)).sheafFiber.map
      ((RfShriek.higher (bcE D e φl) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) q).map
        (shriekGenMap ℓ (bcJ₀ D e j₀ φl) g ν)) = 0 := by sorry
