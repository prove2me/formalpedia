-- Prove2me | Theorems.hex_31.hex_40.Thm_Auto_aux_doublyCancellativeCSRawA_tail_independent
-- name    : Auto.aux_doublyCancellativeCSRawA_tail_independent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:58.129559+00:00
-- url     : https://prove2.me/theorems/3140b089-2ce8-432e-9f3a-cfd854e2aa7a
-- title:
--   Auto: aux doubly Cancellative CSRaw A tail independent
-- statement:
--   The first scalar bracket is independent of the one-dimensional final tail.
--   This is used when the raw pairing shear changes that tail while preserving
--   the first bracket in the doubly-cancellative argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8548-L8585
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8548-L8585

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_doublyCancellativeCSRawA_tail_independent (k : ℕ) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (y : RealVector (k + 1) × RealVector (k + 1)) (t : ℝ)
    (x z : RealVector (k + 1 + 1 - (k + 1))) :
    aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi F
      (y, (t, x)) =
    aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi F
      (y, (t, z)) := by sorry
