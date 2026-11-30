-- Prove2me | Theorems.hex_07.hex_d5.Thm_hasFDerivAt_herglotzDir
-- name    : hasFDerivAt_herglotzDir
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:38:51.593135+00:00
-- url     : https://prove2.me/theorems/07d51b7b-b6a4-550c-915d-c869d3bea327
-- title:
--   has FDeriv At herglotz Dir: has FDeriv At herglotz Dir
-- statement:
--   The has FDeriv At herglotz Dir construction uses the has FDeriv At herglotz Dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8960-L8971
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8960-L8971

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem hasFDerivAt_herglotzDir (k : ℝ) (a : CircFun) (z : ℂ) :
    HasFDerivAt (herglotzDir k a)
      ((ContinuousLinearMap.mul ℝ CircFun (herglotzDir k a z)) ∘L herglotzPhase k) z := by sorry
