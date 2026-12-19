-- Prove2me | Theorems.hex_1e.hex_07.Thm_FiniteEnergyPlane_exists_bound_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn
-- name    : FiniteEnergyPlane.exists_bound_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:26:35.616088+00:00
-- url     : https://prove2.me/theorems/1e075d38-5ac7-5ed5-b94e-462197f099b7
-- title:
--   Locally uniformly convergent pseudoholomorphic half-disks have bounded derivatives up to the boundary
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J_\nu\to J$ in $C^\infty_{loc}(O)$ smooth almost complex structures on $O$, and $L\subseteq E$ a linear subspace with $E=L\oplus J(x)L$ for every $x\in O\cap L$. Put $D^+=\{|z|<1,\ \mathrm{Im}\,z\ge 0\}$.
--
--   Let $u_\nu:D^+\to E$ be $C^1$ maps, $J_\nu$-holomorphic in the interior, with $u_\nu(z)\in L$ for real $z$. Suppose $u_\nu\to v$ locally uniformly on $D^+$, where $v$ is continuous with values in $O$. Then for every $r<1$ there is $M$ such that, for all sufficiently large $\nu$,
--   $$\|Du_\nu(z)\|\le M\qquad\text{for all } |z|\le r,\ \mathrm{Im}\,z\ge 0 .$$
--
--   **Role.** The counterpart, up to a totally real boundary, of the interior statement `JHolomorphic.exists_bound_fderiv_of_tendstoLocallyUniformlyOn`. It supplies the derivative bound that half-disk compactness theorems take as a hypothesis, with no assumption on the energy.
--
--   **Formalization note.** Derivatives are taken within the half-disk (`fderivWithin`), so boundary points are included. The boundary condition is linear; a totally real submanifold is brought to this form by a chart.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Theorems 22-24; H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic half-disks gives `C¹` bounds up to the boundary. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional space
`E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`. Put
`D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`, `J_ν`-holomorphic in its interior, with `u_ν(z) ∈ L` for
real `z`. If `u_ν → v` locally uniformly on `D⁺`, where `v` is continuous with values in `O`, then for every
`r < 1` the derivatives of `u_ν` within `D⁺` are bounded on `{|z| ≤ r, Im z ≥ 0}` uniformly for all large
`ν`. No energy bound is assumed. -/
theorem exists_bound_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E))) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) → ContinuousOn v D → Set.MapsTo v D O →
    TendstoLocallyUniformlyOn u v atTop D →
    ∀ r < 1, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ D, ‖z‖ ≤ r → ‖fderivWithin ℝ (u ν) D z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
