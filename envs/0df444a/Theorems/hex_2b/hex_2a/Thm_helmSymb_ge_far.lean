-- Prove2me | Theorems.hex_2b.hex_2a.Thm_helmSymb_ge_far
-- name    : helmSymb_ge_far
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:28.700628+00:00
-- url     : https://prove2.me/theorems/2b2a7579-d0b7-5b6e-be50-7fb5e61230ed
-- title:
--   helm Symb ge far: helm Symb ge far
-- statement:
--   The helm Symb ge far construction uses the helm Symb ge far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4030-L4035
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4030-L4035

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem helmSymb_ge_far {k : ℝ} (hk : 0 < k) {ξ : ℂ} (h : k / π ≤ ‖ξ‖) :
    3 * π ^ 2 * ‖ξ‖ ^ 2 ≤ helmSymb k ξ := by sorry
