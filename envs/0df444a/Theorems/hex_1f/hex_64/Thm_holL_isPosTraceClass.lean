-- Prove2me | Theorems.hex_1f.hex_64.Thm_holL_isPosTraceClass
-- name    : holL_isPosTraceClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:45.769524+00:00
-- url     : https://prove2.me/theorems/1f64d865-4f62-5d6a-baba-8bb10f0a1ee8
-- title:
--   hol L is Pos Trace Class: hol L is Pos Trace Class
-- statement:
--   `L_{r,k}` is positive and trace class.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1274-L1278
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1274-L1278

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)

theorem holL_isPosTraceClass {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : IsPosTraceClass (holL G k r) := by sorry
