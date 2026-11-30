-- Prove2me | Theorems.hex_46.hex_1e.Thm_L2_inner_toLp
-- name    : L2_inner_toLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:51.215016+00:00
-- url     : https://prove2.me/theorems/461edc33-14aa-51b5-89e8-385a5ba9e328
-- title:
--   L2 inner to Lp: L2 inner to Lp
-- statement:
--   The L2 inner to Lp construction uses the L2 inner to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4661-L4666
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4661-L4666

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem L2_inner_toLp {μ : Measure ℂ} (g : Lp ℂ 2 μ) {f : ℂ → ℂ} (hf : MemLp f 2 μ) :
    ⟪g, hf.toLp f⟫_ℂ = ∫ x, conj (g x) * f x ∂μ := by sorry
