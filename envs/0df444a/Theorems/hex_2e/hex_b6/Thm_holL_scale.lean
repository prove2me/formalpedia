-- Prove2me | Theorems.hex_2e.hex_b6.Thm_holL_scale
-- name    : holL_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:51:05.69627+00:00
-- url     : https://prove2.me/theorems/2eb6bd27-bdca-5ccf-9c84-6bdfaa36c54a
-- title:
--   hol L scale: hol L scale
-- statement:
--   **Rescaling.** `L^{G_s}_{r,k} = s L^{G}_{sr,k}` for `0 ≤ s ≤ 1`, `0 ≤ r < 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3577-L3588
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3577-L3588

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)

theorem holL_scale (hG : DifferentiableOn ℂ G (ball 0 1)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    holL (fun z => G ((s : ℂ) * z)) k r = (s : ℂ) • holL G k (s * r) := by sorry
