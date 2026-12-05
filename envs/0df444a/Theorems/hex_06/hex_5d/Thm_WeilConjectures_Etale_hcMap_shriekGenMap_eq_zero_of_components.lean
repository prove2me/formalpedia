-- Prove2me | Theorems.hex_06.hex_5d.Thm_WeilConjectures_Etale_hcMap_shriekGenMap_eq_zero_of_components
-- name    : WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_components
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:26.202764+00:00
-- url     : https://prove2.me/theorems/065d134c-2c30-5fe0-89c7-73f9434f731e
-- title:
--   Vanishing of compactly supported generator maps, componentwise
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). $H^i(X,\Lambda)$ denotes étale cohomology with coefficients $\Lambda=\mathbb Z/\ell^{\nu+1}$. Let $i:Z\to\bar X$ be a closed immersion, $j:V\to\bar X\setminus Z$ and $h:W\to V$ étale, open immersions $o_k:V_k\to V$ with retractions $r_k$ ($k<n$), a cover of $W$ by pairwise disjoint opens $w_k:W_k\to W$ with étale $h_k:W_k\to V_k$ and $h\circ w_k=o_k\circ h_k$, and a set $S$ of degrees such that $H^s(V,\Lambda)\to H^s(W,\Lambda)$ is zero for $s\in S$. If for each $k$ the vanishing of $H^s(V_k,\Lambda)\to H^s(W_k,\Lambda)$ for $s\in S$ implies the vanishing of $H^q(\bar X,\bar\jmath_!\Lambda_{j o_k h_k})\to H^q(\bar X,\bar\jmath_!\Lambda_{j o_k})$, then $H^q(\bar X,\bar\jmath_!\Lambda_{jh})\to H^q(\bar X,\bar\jmath_!\Lambda_j)$ is zero.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_components
    (ℓ : ℕ) [Fact ℓ.Prime] {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {V W : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j] (h : W ⟶ V)
    [AlgebraicGeometry.Etale h] (ν q : ℕ) {n : ℕ} (Vk : Fin n → Scheme.{0})
    (o : ∀ k, Vk k ⟶ V) [∀ k, IsOpenImmersion (o k)] (r : ∀ k, V ⟶ Vk k)
    (hr : ∀ k, o k ≫ r k = 𝟙 _) (Wk : Fin n → Scheme.{0}) (w : ∀ k, Wk k ⟶ W)
    [∀ k, IsOpenImmersion (w k)] (hcov : ⋃ k, Set.range (w k) = Set.univ)
    (hdisj : ∀ k l, k ≠ l → Disjoint (Set.range (w k)) (Set.range (w l)))
    (hk : ∀ k, Wk k ⟶ Vk k) [∀ k, AlgebraicGeometry.Etale (hk k)] (hsq : ∀ k, w k ≫ h = hk k ≫ o k)
    (S : Set ℕ) (hE : ∀ s ∈ S, ∀ z : Hfin ℓ V ν s, pullbackFin ℓ h ν s z = 0)
    (H : ∀ k, (∀ s ∈ S, ∀ z : Hfin ℓ (Vk k) ν s, pullbackFin ℓ (hk k) ν s z = 0) →
      hcMap i (shriekGenMap ℓ (o k ≫ j) (hk k) ν) q = 0) :
    hcMap i (shriekGenMap ℓ j h ν) q = 0 := by sorry
