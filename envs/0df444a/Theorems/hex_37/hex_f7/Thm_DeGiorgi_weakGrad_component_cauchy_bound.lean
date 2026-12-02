-- Prove2me | Theorems.hex_37.hex_f7.Thm_DeGiorgi_weakGrad_component_cauchy_bound
-- name    : DeGiorgi.weakGrad_component_cauchy_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:47.723583+00:00
-- url     : https://prove2.me/theorems/37f78279-d610-50fa-8060-7b4b65af58b7
-- title:
--   De Giorgi: weak Grad component cauchy bound
-- statement:
--   Component Cauchy bound for weak gradients of smooth extensions.
--   Uses HasWeakPartialDeriv.ae_eq + lintegral_rpow_abs_component_le.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothApproximation.lean#L1380-L1523
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothApproximation.lean#L1380-L1523

import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open SmoothApproximationInternal

theorem DeGiorgi.weakGrad_component_cauchy_bound
    {p : ℝ} (hp : 1 < p)
    {ψ₁ ψ₂ : E → ℝ}
    (_hψ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁) (_hψ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₂)
    (_hψ₁_cpt : HasCompactSupport ψ₁) (_hψ₂_cpt : HasCompactSupport ψ₂)
    {G₁ G₂ : E → E} {i : Fin d}
    (_hG₁_wd : HasWeakPartialDeriv i (fun x => G₁ x i)
        (unitBallExtension (d := d) ψ₁) Set.univ)
    (_hG₂_wd : HasWeakPartialDeriv i (fun x => G₂ x i)
        (unitBallExtension (d := d) ψ₂) Set.univ)
    (_hG₁_memLp : MemLp (fun x => G₁ x i) (ENNReal.ofReal p) volume)
    (_hG₂_memLp : MemLp (fun x => G₂ x i) (ENNReal.ofReal p) volume) :
    ∫⁻ x, (ENNReal.ofReal |G₁ x i - G₂ x i|) ^ p ∂volume ≤
      ∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) (fun x => ψ₁ x - ψ₂ x) x‖) ^ p
        ∂volume := by sorry
