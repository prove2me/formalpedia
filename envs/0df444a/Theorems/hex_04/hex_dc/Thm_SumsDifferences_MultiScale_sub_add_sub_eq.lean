-- Prove2me | Theorems.hex_04.hex_dc.Thm_SumsDifferences_MultiScale_sub_add_sub_eq
-- name    : SumsDifferences.MultiScale.sub_add_sub_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:55.241366+00:00
-- url     : https://prove2.me/theorems/04dc5dcb-b67d-4577-bd5e-255f04cb13d8
-- title:
--   Multi Scale: sub add sub eq
-- statement:
--   The Multi Scale construction uses the sub add sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L44-L48
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L44-L48

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

theorem SumsDifferences.MultiScale.sub_add_sub_eq (B : Finset G) (h : ℕ) :
    (h • B - h • B) - (h • B - h • B) + (h • B - h • B) - B = (3 * h) • B - (3 * h + 1) • B := by sorry
