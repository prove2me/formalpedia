-- Prove2me | Theorems.hex_1b.hex_b4.Thm_integral_image_holomorphic
-- name    : integral_image_holomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:44.61501+00:00
-- url     : https://prove2.me/theorems/1bb4e708-49f2-561d-b3a3-107b17bf3e55
-- title:
--   integral image holomorphic: integral image holomorphic
-- statement:
--   Change of variables for an injective holomorphic map (Bochner integral).
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7221-L7234
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7221-L7234

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integral_image_holomorphic {s : Set ℂ} (hs : IsOpen s) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G s) (hinj : InjOn G s) (h : ℂ → ℝ) :
    ∫ z in G '' s, h z = ∫ η in s, ‖deriv G η‖ ^ 2 * h (G η) := by sorry
