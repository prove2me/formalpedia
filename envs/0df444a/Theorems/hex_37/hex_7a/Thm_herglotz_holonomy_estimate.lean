-- Prove2me | Theorems.hex_37.hex_7a.Thm_herglotz_holonomy_estimate
-- name    : herglotz_holonomy_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:53.580137+00:00
-- url     : https://prove2.me/theorems/377a57c9-e4fb-5201-a5fe-20e843cc6dc7
-- title:
--   herglotz holonomy estimate: herglotz holonomy estimate
-- statement:
--   **Herglotz–holonomy estimate.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9135-L9266
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9135-L9266

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
variable (F : ℂ → ℂ) (k : ℝ)

theorem herglotz_holonomy_estimate {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    {r : ℝ} (hr : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) (a : CircFun) :
    let γ : ℝ → ℂ := fun θ => F (r * exp (θ * I))
    let v := herglotzVec k a (γ 0)
    let Λ := ∫ θ in (0 : ℝ)..(2 * π), |k| / 2 * ‖dAng F r θ‖ * ‖herglotzWave k a (γ θ)‖
    ‖v - holV F k r v‖ ≤ Λ ∧
      -(∫ θ in (0 : ℝ)..(2 * π), -(I * k / 2) * conj (dAng F r θ) *
          herglotzWave k a (γ θ) * conj (herglotzVec k a (γ θ) 0)).im - Λ ^ 2 ≤
        (⟪v, holV F k r v⟫_ℂ).im := by sorry
