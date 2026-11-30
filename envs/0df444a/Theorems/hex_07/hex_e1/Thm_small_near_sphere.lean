-- Prove2me | Theorems.hex_07.hex_e1.Thm_small_near_sphere
-- name    : small_near_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:26.925514+00:00
-- url     : https://prove2.me/theorems/07e12ce9-cc19-5294-9beb-e69e5179368e
-- title:
--   small near sphere: small near sphere
-- statement:
--   A function continuous on `𝔻̄` and vanishing on `𝕋` is small near `𝕋`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7734-L7758
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7734-L7758

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem small_near_sphere {f : ℂ → ℝ} (hc : ContinuousOn f (closedBall 0 1))
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, f z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - δ < ‖z‖ → |f z| ≤ ε := by sorry
