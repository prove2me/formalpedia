-- Prove2me | Theorems.hex_14.hex_1e.Thm_FiniteEnergyPlane_exists_bounded_iteratedFDerivWithin_halfDisk
-- name    : FiniteEnergyPlane.exists_bounded_iteratedFDerivWithin_halfDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T08:41:30.636146+00:00
-- url     : https://prove2.me/theorems/141edd7a-db0d-5cde-af90-3a2ec1fe5444
-- title:
--   Smoothness and uniform derivative bounds up to the boundary for pseudoholomorphic half-disks with totally real boundary
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subset E$ open, $J_\nu\to J$ in $C^\infty_{loc}(O)$ smooth almost complex structures on $O$, and $L\subset E$ a linear subspace with $E=L\oplus J(x)L$ for all $x\in O\cap L$. Put
--   $$D^+=\{|z|<1,\ \operatorname{Im}z\ge0\},\qquad D^+_0=\{|z|<1,\ \operatorname{Im}z>0\}.$$
--   Let $u_\nu:D^+\to E$ be of class $C^1$, $J_\nu$-holomorphic on $D^+_0$, with values in a fixed compact $K_0\subset O$, with $u_\nu(z)\in L$ for real $z$, and with first derivatives bounded on $D^+_0$ uniformly in $\nu$. Then there is $N$ such that every $u_\nu$ with $\nu\ge N$ is $C^\infty$ on $D^+$, up to the real axis, and for every $r<1$ and every $m\in\mathbb{N}$ the $m$-th derivatives of the $u_\nu$ within $D^+$ are bounded on $D^+\cap\{|z|\le r\}$ uniformly in $\nu\ge N$.
--
--   Role: regularity and a priori estimates up to a totally real boundary for sequences of pseudoholomorphic half-disks; the condition $E=L\oplus J(x)L$ is assumed for the limit structure $J$ only.
--
--   **Formalization Note** Derivatives within $D^+$ are `iteratedFDerivWithin ℝ m (u ν) D`; smoothness on $D^+$ is `ContDiffOn ℝ ∞`; the sequence $u_\nu$ is only prescribed on $D^+$.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 22 and 24

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorems 22 and 24, in local form. Let `J_ν → J` in `C^∞_loc` be smooth almost complex
structures on an open set `O` of a finite-dimensional real vector space `E`, and `L ⊆ E` a linear subspace with
`E = L ⊕ J(x) L` for every `x ∈ O ∩ L`. Put `D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`,
`J_ν`-holomorphic in its interior, with values in a fixed compact `K₀ ⊆ O`, with `u_ν(z) ∈ L` for real `z`,
and with uniformly bounded first derivative. Then, from some index `N` on, every `u_ν` is `C^∞` on `D⁺`
(up to the real axis), and on each `D⁺ ∩ {|z| ≤ r}` with `r < 1` every derivative within `D⁺` is bounded
uniformly in `ν ≥ N`. -/
theorem exists_bounded_iteratedFDerivWithin_halfDisk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    ∃ N : ℕ, (∀ ν ≥ N, ContDiffOn ℝ ∞ (u ν) D) ∧
      ∀ r < 1, ∀ m : ℕ, ∃ M : ℝ, ∀ ν ≥ N, ∀ z ∈ D, ‖z‖ ≤ r →
        ‖iteratedFDerivWithin ℝ m (u ν) D z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
