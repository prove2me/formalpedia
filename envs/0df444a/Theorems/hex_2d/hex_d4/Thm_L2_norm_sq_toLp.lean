-- Prove2me | Theorems.hex_2d.hex_d4.Thm_L2_norm_sq_toLp
-- name    : L2_norm_sq_toLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:50.267006+00:00
-- url     : https://prove2.me/theorems/2dd4357f-a739-5120-a7e7-451b6061e701
-- title:
--   L2 norm sq to Lp: L2 norm sq to Lp
-- statement:
--   The L2 norm sq to Lp construction uses the L2 norm sq to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4649-L4659
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4649-L4659

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem L2_norm_sq_toLp {μ : Measure ℂ} {f : ℂ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by sorry
