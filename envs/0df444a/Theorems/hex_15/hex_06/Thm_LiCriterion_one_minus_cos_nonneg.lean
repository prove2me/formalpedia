-- Prove2me | Theorems.hex_15.hex_06.Thm_LiCriterion_one_minus_cos_nonneg
-- name    : LiCriterion.one_minus_cos_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:05:05.990509+00:00
-- url     : https://prove2.me/theorems/15060f07-ba47-575b-b467-d05179354d41
-- title:
--   Li Criterion: one minus cos nonneg
-- statement:
--   Key inequality: 1 - cos(α) ≥ 0 for any real α.
--       This follows since -1 ≤ cos(α) ≤ 1.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1945-L1947
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1945-L1947

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.one_minus_cos_nonneg (α : ℝ) : 0 ≤ 1 - Real.cos α := by sorry
