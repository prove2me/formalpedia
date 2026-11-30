-- Prove2me | Theorems.hex_19.hex_3e.Thm_AaronsonAmbainis_DetLow_pairMat_mul_pairMat
-- name    : AaronsonAmbainis.DetLow.pairMat_mul_pairMat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T22:27:39.727493+00:00
-- url     : https://prove2.me/theorems/193ea996-12f3-4b94-a574-95608749cb1f
-- title:
--   Det Low: pair Mat mul pair Mat
-- statement:
--   The Det Low construction uses the pair Mat mul pair Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/physical-superintelligence/aaronson-ambainis/blob/2a6ceaef872ae993708950f951989134084b851a/AaronsonAmbainis/DetLow/RowOps.lean#L74-L90
-- source:
--   https://github.com/physical-superintelligence/aaronson-ambainis/blob/2a6ceaef872ae993708950f951989134084b851a/AaronsonAmbainis/DetLow/RowOps.lean#L74-L90

import Definitions.hex_fa.hex_35.Def_AaronsonAmbainis_DetLow_Basic
import Definitions.hex_21.hex_d1.Def_AaronsonAmbainis_DetLow_RowOps
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.DetLow
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem AaronsonAmbainis.DetLow.pairMat_mul_pairMat (g : Cube ι → Bool) (j : ι) : pairMat g j * pairMat g j = 0 := by sorry
