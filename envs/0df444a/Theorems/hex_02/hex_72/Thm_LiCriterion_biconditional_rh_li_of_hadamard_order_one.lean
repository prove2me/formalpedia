-- Prove2me | Theorems.hex_02.hex_72.Thm_LiCriterion_biconditional_rh_li_of_hadamard_order_one
-- name    : LiCriterion.biconditional_rh_li_of_hadamard_order_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:29.582352+00:00
-- url     : https://prove2.me/theorems/02721a80-3814-4c6f-892a-f875184a8a88
-- title:
--   Li Criterion: biconditional rh li of hadamard order one
-- statement:
--   The Li criterion biconditional under the clean Hadamard order assumptions for `riemannXi`.
--
--   This packages the multiplicity-aware genus-one bridge and removes the last explicit
--   shifted-factorization hypothesis from the biconditional.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/RHBridge.lean#L105-L112
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/RHBridge.lean#L105-L112

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion

theorem LiCriterion.biconditional_rh_li_of_hadamard_order_one
    (hfinite : Hadamard.hasFiniteOrder riemannXi)
    (horder : Hadamard.order riemannXi ≤ 1) :
    (RiemannHypothesis ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by sorry
