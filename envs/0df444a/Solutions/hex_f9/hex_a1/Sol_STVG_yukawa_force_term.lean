-- Prove2me | solution 1 for STVG.yukawa_force_term
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T21:03:40.487565+00:00
-- url     : https://prove2.me/submissions/25aaef77-4950-4d93-9899-6351d7508c68

import Definitions.hex_d7.hex_f0.Def_STVG_weak_field
namespace STVG

theorem yk_hd (β μ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (yukawaProfile β μ) (β * Real.exp (-μ * r) * (1 + μ * r) / r ^ 2) r := by
  have h1 : HasDerivAt (fun x : ℝ => -β * Real.exp (-μ * x)) (-β * (Real.exp (-μ * r) * (-μ))) r := by
    have := ((hasDerivAt_id r).const_mul (-μ)).exp
    simpa using this.const_mul (-β)
  have h2 := h1.div (hasDerivAt_id r) hr
  unfold yukawaProfile
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem yk_deriv (β μ r : ℝ) (hr : r ≠ 0) :
    deriv (yukawaProfile β μ) r = β * Real.exp (-μ * r) * (1 + μ * r) / r ^ 2 :=
  (yk_hd β μ r hr).deriv

theorem yukawa_force_term (β μ σ r : ℝ) (hr : 0 < r) :
    σ * deriv (yukawaProfile β μ) r =
      (σ * β) * Real.exp (-μ * r) / r ^ 2 * (1 + μ * r) := by
  rw [yk_deriv β μ r hr.ne']
  ring

theorem yk_hd2 (β μ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => β * Real.exp (-μ * x) * (1 + μ * x) / x ^ 2)
      (β * Real.exp (-μ * r) * (-2 * μ / r ^ 2 - μ ^ 2 / r - 2 / r ^ 3)) r := by
  have h1 : HasDerivAt (fun x : ℝ => β * Real.exp (-μ * x) * (1 + μ * x))
      (β * (Real.exp (-μ * r) * (-μ)) * (1 + μ * r) + β * Real.exp (-μ * r) * μ) r := by
    have he := ((hasDerivAt_id r).const_mul (-μ)).exp
    have hl : HasDerivAt (fun x : ℝ => 1 + μ * x) μ r := by
      simpa using ((hasDerivAt_id r).const_mul μ).const_add 1
    refine ((he.const_mul β).mul hl).congr_deriv ?_
    simp
  have h2 := h1.div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)
  refine h2.congr_deriv ?_
  simp only [Pi.pow_apply, id]
  field_simp
  ring

theorem yukawa_profile_solves_helmholtz (β μ r : ℝ) (hr : 0 < r) :
    radialHelmholtzResidual μ (yukawaProfile β μ) r = 0 := by
  unfold radialHelmholtzResidual
  have hev : deriv (yukawaProfile β μ) =ᶠ[nhds r]
      (fun x : ℝ => β * Real.exp (-μ * x) * (1 + μ * x) / x ^ 2) := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact yk_deriv β μ x hx.ne'
  rw [hev.deriv_eq, (yk_hd2 β μ r hr.ne').deriv, yk_deriv β μ r hr.ne']
  unfold yukawaProfile
  field_simp
  ring

end STVG

theorem solution (β μ σ r : ℝ) (hr : 0 < r) :
    σ * deriv (STVG.yukawaProfile β μ) r =
      (σ * β) * Real.exp (-μ * r) / r ^ 2 * (1 + μ * r) :=
  STVG.yukawa_force_term β μ σ r hr
