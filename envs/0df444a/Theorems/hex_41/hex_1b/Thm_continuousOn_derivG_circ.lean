-- Prove2me | Theorems.hex_41.hex_1b.Thm_continuousOn_derivG_circ
-- name    : continuousOn_derivG_circ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:58:43.501647+00:00
-- url     : https://prove2.me/theorems/411b2b58-af08-4de7-b2fd-2bfce63b4007
-- title:
--   continuous On deriv G circ: continuous On deriv G circ
-- statement:
--   The continuous On deriv G circ construction uses the continuous On deriv G circ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1472-L1477
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1472-L1477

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

theorem continuousOn_derivG_circ (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (fun p : ℝ × ℝ => deriv G ((p.1 : ℂ) * exp (p.2 * I))) (Icc 0 b ×ˢ univ) := by sorry
