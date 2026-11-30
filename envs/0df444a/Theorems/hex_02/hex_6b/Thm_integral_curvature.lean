-- Prove2me | Theorems.hex_02.hex_6b.Thm_integral_curvature
-- name    : integral_curvature
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:00.819415+00:00
-- url     : https://prove2.me/theorems/026b3898-f199-530d-8626-09fbcb5485a1
-- title:
--   integral curvature: integral curvature
-- statement:
--   `∫₀^{2π} W_r^* (∂_r C_θ) W_r dθ = V_r^* B_r V_r - B_r - (ik²/2) A_r`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L751-L778
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L751-L778

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem integral_curvature (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..(2 * π), star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t) =
      star (holV G k r) * coefRad G k r * holV G k r - coefRad G k r -
        (I * k ^ 2 / 2) • holA G k r := by sorry
