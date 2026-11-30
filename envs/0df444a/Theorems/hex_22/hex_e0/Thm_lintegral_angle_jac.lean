-- Prove2me | Theorems.hex_22.hex_e0.Thm_lintegral_angle_jac
-- name    : lintegral_angle_jac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:14.777269+00:00
-- url     : https://prove2.me/theorems/22e09b86-a458-564e-b593-006713e5b8d5
-- title:
--   lintegral angle jac: lintegral angle jac
-- statement:
--   The angular integral of the Jacobian.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L84-L107
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L84-L107

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem lintegral_angle_jac (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * ENNReal.ofReal (‖deriv G (r * exp (θ * I))‖ ^ 2) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), jac G r θ) := by sorry
