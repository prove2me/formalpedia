-- Prove2me | Theorems.hex_13.hex_70.Thm_herglotzDir_mul_phase
-- name    : herglotzDir_mul_phase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:39:08.82792+00:00
-- url     : https://prove2.me/theorems/13708cde-ef71-5a1c-aedd-bad9f60a9460
-- title:
--   herglotz Dir mul phase: herglotz Dir mul phase
-- statement:
--   The herglotz Dir mul phase construction uses the herglotz Dir mul phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8973-L8976
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8973-L8976

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem herglotzDir_mul_phase (k : ℝ) (a : CircFun) (z w : ℂ) :
    herglotzDir k a z * herglotzPhase k w = (-(I * k / 2)) •
      (w • (herglotzDir k a z * fourier (-1)) + conj w • (herglotzDir k a z * fourier 1)) := by sorry
