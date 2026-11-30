-- Prove2me | Theorems.hex_3b.hex_8b.Thm_tendsto_int_tail
-- name    : tendsto_int_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:03.399813+00:00
-- url     : https://prove2.me/theorems/3b8b6042-f1aa-5b55-8639-567e4fbe49b5
-- title:
--   tendsto int tail: tendsto int tail
-- statement:
--   The tails `Σ_{|m| > N} m⁻²` tend to `0`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2223-L2236
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2223-L2236

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem tendsto_int_tail :
    Tendsto (fun N : ℕ => ∑' m : ℤ, if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) atTop (𝓝 0) := by sorry
