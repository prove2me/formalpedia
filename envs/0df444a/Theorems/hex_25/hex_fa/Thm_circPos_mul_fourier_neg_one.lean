-- Prove2me | Theorems.hex_25.hex_fa.Thm_circPos_mul_fourier_neg_one
-- name    : circPos_mul_fourier_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:07.076547+00:00
-- url     : https://prove2.me/theorems/25fada96-ec5e-576d-b9bd-fba7c173d0e6
-- title:
--   circ Pos mul fourier neg one: circ Pos mul fourier neg one
-- statement:
--   The circ Pos mul fourier neg one construction uses the circ Pos mul fourier neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8915-L8919
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8915-L8919

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem circPos_mul_fourier_neg_one (g : CircFun) :
    circPos (g * fourier (-1)) = shiftAdj (circPos g) := by sorry
