-- Prove2me | Theorems.hex_1c.hex_b0.Thm_greenPot_test_smooth
-- name    : greenPot_test_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:16:08.903239+00:00
-- url     : https://prove2.me/theorems/1cb0b89e-210b-572b-9b30-c28dc013d9da
-- title:
--   green Pot test smooth: green Pot test smooth
-- statement:
--   Green potentials of test functions are smooth on a neighbourhood of `𝔻̄`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L208-L211
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L208-L211

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem greenPot_test_smooth {q : ℂ → ℝ} (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    ∃ R > 1, ContDiffOn ℝ (⊤ : ℕ∞) (greenPot q) (ball 0 R) := by sorry
