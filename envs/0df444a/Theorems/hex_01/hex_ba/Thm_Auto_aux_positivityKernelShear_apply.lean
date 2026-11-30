-- Prove2me | Theorems.hex_01.hex_ba.Thm_Auto_aux_positivityKernelShear_apply
-- name    : Auto.aux_positivityKernelShear_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:48.754291+00:00
-- url     : https://prove2.me/theorems/01ba340b-7eaf-5f50-919a-604bcf1ac22d
-- title:
--   Auto: aux positivity Kernel Shear apply
-- statement:
--   The literal coordinate formula for the positivity-kernel affine shear.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9235-L9240
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9235-L9240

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

theorem Auto.aux_positivityKernelShear_apply (k : ℕ) (i : Fin (k + 1))
    (u : RealVector (k + 1) × ℝ) (q : ℝ) :
    aux_positivityKernelShear k i (u, q) =
      (((eraseVector i u.1, u.2 - q), u.1 i + q), q) := by sorry
