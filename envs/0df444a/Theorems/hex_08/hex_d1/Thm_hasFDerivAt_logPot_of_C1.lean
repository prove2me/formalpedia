-- Prove2me | Theorems.hex_08.hex_d1.Thm_hasFDerivAt_logPot_of_C1
-- name    : hasFDerivAt_logPot_of_C1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:24.66848+00:00
-- url     : https://prove2.me/theorems/08d1177b-aa64-5ffd-b192-8f86b5a074f2
-- title:
--   has FDeriv At log Pot of C1: has FDeriv At log Pot of C1
-- statement:
--   **Derivative of the logarithmic potential of a `C¹_c` function.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5789-L5874
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5789-L5874

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}

theorem hasFDerivAt_logPot_of_C1 (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (w₀ : ℂ) :
    HasFDerivAt (logPot h) (logPot (dirDeriv h 1) w₀ • Complex.reCLM +
      logPot (dirDeriv h Complex.I) w₀ • Complex.imCLM) w₀ := by sorry
