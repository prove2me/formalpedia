-- Prove2me | Theorems.hex_04.hex_ea.Thm_posTrace_holL
-- name    : posTrace_holL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:29:36.286656+00:00
-- url     : https://prove2.me/theorems/04ea4cf1-4dbb-5d4f-9c07-967cdd3aeef3
-- title:
--   pos Trace hol L: pos Trace hol L
-- statement:
--   `tr L_{r,k} = (k²/2) ∫₀^{2π} r |G'(r e^{iθ})|² dθ` for `0 ≤ r < 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L240-L245
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L240-L245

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

theorem posTrace_holL (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    posTrace (holL G k r) =
      ENNReal.ofReal (k ^ 2 / 2) * ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), jac G r θ) := by sorry
