-- Prove2me | Theorems.hex_06.hex_f1.Thm_integral_exp_int_mul
-- name    : integral_exp_int_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:01.484874+00:00
-- url     : https://prove2.me/theorems/06f15c2a-01bc-5105-a061-fa6b90ccfc94
-- title:
--   integral exp int mul: integral exp int mul
-- statement:
--   The integral exp int mul construction uses the integral exp int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1946-L1957
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1946-L1957

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_exp_int_mul (j : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, cexp (j * θ * I) = if j = 0 then 2 * π else 0 := by sorry
