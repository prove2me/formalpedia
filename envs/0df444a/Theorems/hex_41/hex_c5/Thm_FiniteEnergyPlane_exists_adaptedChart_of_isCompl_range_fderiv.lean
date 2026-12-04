-- Prove2me | Theorems.hex_41.hex_c5.Thm_FiniteEnergyPlane_exists_adaptedChart_of_isCompl_range_fderiv
-- name    : FiniteEnergyPlane.exists_adaptedChart_of_isCompl_range_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T15:03:10.727346+00:00
-- url     : https://prove2.me/theorems/41c56a7d-1328-53a4-bd4b-8baa04ac2015
-- title:
--   Adapted chart along a totally real embedded disk
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $W_0\subset E$ open, and $J$ a smooth almost complex structure on $W_0$. Let $e:\mathbb{C}\to E$ be smooth and $K\subset\mathbb{C}$ compact with $e(K)\subset W_0$ and $e$ injective on $K$, and suppose that for every $z\in K$ the derivative $De(z)$ is injective and the plane $P_z=De(z)(\mathbb{C})$ and $J(e(z))P_z$ are complementary in $E$.
--
--   Then there are open sets $O\subset\mathbb{R}^4$ (Euclidean) and $W\subset E$ with $e(K)\subset W$, smooth maps $\Phi:O\to W$ and $\Psi:W\to O$ inverse to each other, with $\Phi(O)\subset W_0$ and $D\Phi(p)$ bijective for $p\in O$, a linear subspace $L\subset\mathbb{R}^4$ with $\Psi(e(K))\subset L$, and a linear map $J_0$ of $\mathbb{R}^4$ with $\langle J_0a,b\rangle=0$ for all $a,b\in L$, such that the pulled-back structure satisfies
--   $$D\Phi(p)^{-1}\,J(\Phi(p))\,D\Phi(p)=J_0\qquad\text{for all }p\in O\cap L .$$
--
--   Role: straightens a totally real disk to a linear subspace on which the pulled-back almost complex structure is a fixed linear complex structure orthogonal to it; used to reduce boundary estimates for pseudoholomorphic curves to a flat model.
--
--   **Formalization Note** $\mathbb{R}^4$ is `EuclideanSpace ℝ (Fin 4)`; the pulled-back structure is `(fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p))`. Smoothness is `ContDiffOn ℝ ∞` on $O$ and $W$.
-- source:
--   Standard (tubular neighbourhood chart of a totally real submanifold); cf. D. McDuff, D. Salamon, J-holomorphic curves and symplectic topology, 2nd ed., AMS 2012

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Adapted chart along a totally real disk. Let `E` be a finite-dimensional real vector space, `J` a
smooth almost complex structure on an open set `W₀ ⊆ E`, `e : ℂ → E` smooth, and `K ⊆ ℂ` compact
with `e(K) ⊆ W₀`, `e` injective on `K`, and, for `z ∈ K`, `De(z)` injective with the plane
`P = De(z)(ℂ)` and `J(e z) P` complementary. Then there are open sets `O ⊆ ℝ⁴` (Euclidean) and
`W ⊆ E` with `e(K) ⊆ W`, mutually inverse smooth maps `Φ : O → W` and `Ψ : W → O` with `Φ(O) ⊆ W₀`
and `DΦ` bijective on `O`, a linear subspace `L ⊆ ℝ⁴` with `Ψ(e(K)) ⊆ L`, and a linear map `J₀` with
`⟪J₀ a, b⟫ = 0` for all `a, b ∈ L`, such that the pulled-back structure
`DΦ(p)⁻¹ J(Φ p) DΦ(p)` equals `J₀` at every `p ∈ O ∩ L`. -/
theorem exists_adaptedChart_of_isCompl_range_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (W₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J W₀) (e : ℂ → E) (he : ContDiff ℝ ∞ e)
    (K : Set ℂ) (hK : IsCompact K) (hKW : Set.MapsTo e K W₀) (hinj : Set.InjOn e K)
    (hdinj : ∀ z ∈ K, Function.Injective (fderiv ℝ e z))
    (htr : ∀ z ∈ K, IsCompl (LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] E)).map (J (e z) : E →ₗ[ℝ] E))) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 4))) (W : Set E) (Φ : EuclideanSpace ℝ (Fin 4) → E)
      (Ψ : E → EuclideanSpace ℝ (Fin 4)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)),
      IsOpen O ∧ IsOpen W ∧ ContDiffOn ℝ ∞ Φ O ∧ ContDiffOn ℝ ∞ Ψ W ∧
      Set.MapsTo Φ O (W ∩ W₀) ∧ Set.MapsTo Ψ W O ∧ (∀ y ∈ W, Φ (Ψ y) = y) ∧
      (∀ p ∈ O, Ψ (Φ p) = p) ∧ (∀ p ∈ O, Function.Bijective (fderiv ℝ Φ p)) ∧
      e '' K ⊆ W ∧ (∀ z ∈ K, Ψ (e z) ∈ L) ∧
      (∀ p ∈ O, p ∈ L → (fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p)) = J₀) ∧
      ∀ a ∈ L, ∀ b ∈ L, inner ℝ (J₀ a) b = 0 := by
  sorry

end FiniteEnergyPlane
