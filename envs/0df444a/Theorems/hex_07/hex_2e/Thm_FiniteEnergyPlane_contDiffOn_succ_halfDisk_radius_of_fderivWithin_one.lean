-- Prove2me | Theorems.hex_07.hex_2e.Thm_FiniteEnergyPlane_contDiffOn_succ_halfDisk_radius_of_fderivWithin_one
-- name    : FiniteEnergyPlane.contDiffOn_succ_halfDisk_radius_of_fderivWithin_one
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T15:10:27.282377+00:00
-- url     : https://prove2.me/theorems/072e0d44-82bf-5c8e-8606-2bb51d7bac23
-- title:
--   A C¹ pseudoholomorphic half-disk of radius ρ is C^{n+1} once it and its tangential derivative are Cⁿ
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open and $J$ a smooth almost complex structure on $O$. Let $\rho>0$ and put
--   $$D^+_\rho=\{|z|<\rho,\ \operatorname{Im}z\ge0\},\qquad D^+_{\rho,0}=\{|z|<\rho,\ \operatorname{Im}z>0\}.$$
--   Let $u$ be of class $C^1$ on $D^+_\rho$ with values in $O$, and $J$-holomorphic on $D^+_{\rho,0}$. Let $\partial_su(z)$ denote the derivative of $u$ within $D^+_\rho$ at $z$ in the direction $1$. If for some $n\in\mathbb N$ both $u$ and $z\mapsto\partial_su(z)$ are of class $C^n$ on $D^+_\rho$, then $u$ is of class $C^{n+1}$ on $D^+_\rho$.
--
--   Role: for pseudoholomorphic half-disks of any radius, regularity up to the real axis is controlled by the regularity of the single partial derivative $\partial_su$. This generalizes `FiniteEnergyPlane.contDiffOn_succ_halfDisk_of_fderivWithin_one` (the case $\rho=1$).
--
--   **Formalization Note** $\partial_su$ is `fderivWithin ℝ u {z | ‖z‖ < ρ ∧ 0 ≤ z.im} z 1`; $C^k$ on $D^+_\rho$ is `ContDiffOn ℝ k _ {z | ‖z‖ < ρ ∧ 0 ≤ z.im}`, with `k` a natural number cast.
-- source:
--   Standard; Cauchy–Riemann equation for pseudoholomorphic maps

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Regularity from the `s`-derivative on a half-disk of radius `ρ`. Let `J` be a smooth almost
complex structure on an open set `O` of a finite-dimensional real vector space `E`, `ρ > 0` and
`D⁺_ρ = {|z| < ρ, Im z ≥ 0}`. Let `u` be `C¹` on `D⁺_ρ` with values in `O` and `J`-holomorphic on
`{|z| < ρ, Im z > 0}`. If `u` and `∂ₛu = Du(·) 1` (the derivative within `D⁺_ρ`) are both `C^n` on
`D⁺_ρ`, then `u` is `C^{n+1}` on `D⁺_ρ`. -/
theorem contDiffOn_succ_halfDisk_radius_of_fderivWithin_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (ρ : ℝ) (hρ : 0 < ρ) (u : ℂ → E) (n : ℕ)
    (hu1 : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hun : ContDiffOn ℝ n u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hds : ContDiffOn ℝ n (fun z => fderivWithin ℝ u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} z 1)
      {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 1) u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane
