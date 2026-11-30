-- Prove2me | Theorems.hex_25.hex_2b.Thm_holW_sub_holW
-- name    : holW_sub_holW
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:41.921484+00:00
-- url     : https://prove2.me/theorems/252b6eae-7d77-53de-a87b-a713634b0134
-- title:
--   hol W sub hol W: hol W sub hol W
-- statement:
--   The Duhamel identity for the angular transport.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L516-L559
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L516-L559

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

theorem holW_sub_holW (hG : DifferentiableOn ℂ G (ball 0 1)) {r s : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Ico (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    holW G k s θ - holW G k r θ = holW G k r θ * ∫ t in (0 : ℝ)..θ,
      star (holW G k r t) * (coefAng G k s t - coefAng G k r t) * holW G k s t := by sorry
