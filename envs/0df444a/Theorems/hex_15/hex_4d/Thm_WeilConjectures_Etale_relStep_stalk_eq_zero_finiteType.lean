-- Prove2me | Theorems.hex_15.hex_4d.Thm_WeilConjectures_Etale_relStep_stalk_eq_zero_finiteType
-- name    : WeilConjectures.Etale.relStep_stalk_eq_zero_finiteType
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:35.31589+00:00
-- url     : https://prove2.me/theorems/154dd8d1-6354-5ed7-9f40-82e8c2da4b27
-- title:
--   Vanishing of stalks over a finitely generated base
-- statement:
--   An elementary fibration datum $D$ over a finitely generated algebra $A$ over a perfect field $K$, $\ell$ invertible in $A$, consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$).
--
--   Let $a:W\to X$ be an open immersion with $W$ affine and smooth of relative dimension $1$ over $A$, $J:W_0\to W$ étale with $W_0$ affine, $g:V\to W_0$ étale with $V$ affine, and $t:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ with $\Omega$ algebraically closed such that every element of $\Omega$ is a root of a nonzero polynomial with coefficients in (the image of) $A$. If the restriction maps $H^v\big((W_0)_t,\Lambda\big)\to H^v(V_t,\Lambda)$ on the geometric fibres at $t$ vanish for $1\le v\le 2$, then for every $q\neq 2$ the stalk at $t$ of $R^q(f\circ a)_!\Lambda_{J\circ g}\to R^q(f\circ a)_!\Lambda_J$ is zero.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, pp. 148–149 (PDF pp. 164–165). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7, p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

set_option autoImplicit false
open WeilConjectures WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
open WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.relStep_stalk_eq_zero_finiteType (ℓ : ℕ) [Fact ℓ.Prime]
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (hℓ : IsUnit (ℓ : A)) (D : ElemFibData A) {W W₀ V : Scheme.{0}}
    (a : W ⟶ D.X) [IsOpenImmersion a] [SmoothOfRelativeDimension 1 (a ≫ D.f)] [IsAffine W]
    (J : W₀ ⟶ W) [AlgebraicGeometry.Etale J] [IsAffine W₀] (g : V ⟶ W₀) [AlgebraicGeometry.Etale g]
    [IsAffine V] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))
    (hs : ∀ y : Ω, ∃ p : Polynomial A, p.map (Spec.preimage t).hom ≠ 0 ∧
      (p.map (Spec.preimage t).hom).eval y = 0) (ν : ℕ)
    (hE : ∀ v, 1 ≤ v → v ≤ 2 → ∀ z,
      pullbackH (pullback.snd g (pullback.fst J (pullback.fst a (pullback.fst D.f t))))
        (Lam.{0} ℓ ν) v z = 0) :
    ∀ q, q ≠ 2 → (Scheme.pointSmallEtale t).sheafFiber.map
      ((RfShriek.higher a D.f q).map (shriekGenMap ℓ J g ν)) = 0 := by sorry
