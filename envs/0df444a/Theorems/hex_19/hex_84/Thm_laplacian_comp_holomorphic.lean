-- Prove2me | Theorems.hex_19.hex_84.Thm_laplacian_comp_holomorphic
-- name    : laplacian_comp_holomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:35.180909+00:00
-- url     : https://prove2.me/theorems/19848b8c-2369-581a-9872-28d0b997e22c
-- title:
--   laplacian comp holomorphic: laplacian comp holomorphic
-- statement:
--   **Conformal invariance of the Laplacian.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7149-L7202
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7149-L7202

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem laplacian_comp_holomorphic {f : ℂ → ℝ} {G : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) {z : ℂ}
    (hz : z ∈ S) (hG : DifferentiableOn ℂ G S) (hf : ContDiffAt ℝ 2 f (G z)) :
    Laplacian.laplacian (f ∘ G) z = ‖deriv G z‖ ^ 2 * Laplacian.laplacian f (G z) := by sorry
