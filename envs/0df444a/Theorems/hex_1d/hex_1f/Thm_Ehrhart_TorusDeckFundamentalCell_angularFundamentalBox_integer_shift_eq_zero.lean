-- Prove2me | Theorems.hex_1d.hex_1f.Thm_Ehrhart_TorusDeckFundamentalCell_angularFundamentalBox_integer_shift_eq_zero
-- name    : Ehrhart.TorusDeckFundamentalCell.angularFundamentalBox_integer_shift_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:01.857667+00:00
-- url     : https://prove2.me/theorems/1d1febfa-1278-4816-8476-9a1837074d0d
-- title:
--   Ehrhart.TorusDeckFundamentalCell.angularFundamentalBox_integer_shift_eq_zero
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.TorusDeckFundamentalCell
open Set Function Filter MeasureTheory Matrix
open WeightedTorusDistributionBridge TorusDeckPeriodization
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  MatrixOrder Topology ContDiff Convolution

theorem Ehrhart.TorusDeckFundamentalCell.angularFundamentalBox_integer_shift_eq_zero
    {n : ℕ} {b t : Space n}
    (ht : t ∈ angularFundamentalBox b)
    {q : Fin n → ℤ}
    (hq : (fun i : Fin n => t i + (q i : ℝ)) ∈
      angularFundamentalBox b) :
    q = 0 := by sorry
