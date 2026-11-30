-- Prove2me | Theorems.hex_40.hex_31.Thm_Hadamard_ZeroCounting_maxModulus_le_exp_rpow_of_order_le_one
-- name    : Hadamard.ZeroCounting.maxModulus_le_exp_rpow_of_order_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:42.964242+00:00
-- url     : https://prove2.me/theorems/4031c667-ef10-4410-9a40-a77db32097d2
-- title:
--   Zero Counting: max Modulus le exp rpow of order le one
-- statement:
--   The Zero Counting construction uses the max Modulus le exp rpow of order le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroCounting.lean#L103-L157
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroCounting.lean#L103-L157

import Mathlib.Analysis.Complex.JensenFormula
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
open Hadamard
open Hadamard.ZeroCounting
open Metric MeromorphicOn

theorem Hadamard.ZeroCounting.maxModulus_le_exp_rpow_of_order_le_one (f : ℂ → ℂ)
    (hf_finite : hasFiniteOrder f) (hf_order_le : order f ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ r : ℝ, R₀ ≤ r → maxModulus f r ≤ Real.exp (r ^ (1 + ε)) := by sorry
