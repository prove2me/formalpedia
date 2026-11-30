-- Prove2me | Theorems.hex_46.hex_70.Thm_SoberonConvexBody_Cells_equalCellMasses_iff_cellWalsh_zero
-- name    : SoberonConvexBody.Cells.equalCellMasses_iff_cellWalsh_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:09.936229+00:00
-- url     : https://prove2.me/theorems/4670afac-57bb-5600-9e54-2e58de286309
-- title:
--   Cells: equal Cell Masses iff cell Walsh zero
-- statement:
--   Exact finite-Fourier characterization of sixteen equal cell masses.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L143-L149
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L143-L149

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.Cells.equalCellMasses_iff_cellWalsh_zero
    (μ : Measure E4) [IsFiniteMeasure μ] (c : HyperplaneCfg) :
    EqualCellMasses μ c ↔
      ∀ I : Walsh4.Index, I.Nonempty → cellWalsh μ c I = 0 := by sorry
