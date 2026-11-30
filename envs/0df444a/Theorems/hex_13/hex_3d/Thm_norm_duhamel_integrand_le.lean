-- Prove2me | Theorems.hex_13.hex_3d.Thm_norm_duhamel_integrand_le
-- name    : norm_duhamel_integrand_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:56.08137+00:00
-- url     : https://prove2.me/theorems/133ddc40-5e2f-5728-b97e-6b0227158ae3
-- title:
--   norm duhamel integrand le: norm duhamel integrand le
-- statement:
--   Pointwise estimate for the Duhamel integrand.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L562-L588
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L562-L588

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

theorem norm_duhamel_integrand_le (hG : DifferentiableOn ℂ G (ball 0 1)) {r s t : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc 0 (2 * π)) :
    ‖star (holW G k r t) * (coefAng G k s t - coefAng G k r t) * holW G k s t -
        (s - r : ℂ) • (star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t)‖ ≤
      2 * |k| * ‖dAng G s t - dAng G r t - (s - r) * dMix G r t‖ +
        2 * |k| * ‖dAng G s t - dAng G r t‖ * ‖holW G k s t - holW G k r t‖ := by sorry
