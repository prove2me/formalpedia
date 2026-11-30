-- Prove2me | Theorems.hex_39.hex_ee.Thm_spectralTail_holL_pos
-- name    : spectralTail_holL_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:13:58.883906+00:00
-- url     : https://prove2.me/theorems/39ee840a-2d74-5ebb-b4e4-dca608e4f3ca
-- title:
--   spectral Tail hol L pos: spectral Tail hol L pos
-- statement:
--   For `0 < r < 1` and every `m`, `τ_m(L_{r,k}) > 0`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1724-L1729
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1724-L1729

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem spectralTail_holL_pos (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : InjOn G (ball 0 1)) (hk : 0 < k) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < spectralTail m (holL G k r) := by sorry
