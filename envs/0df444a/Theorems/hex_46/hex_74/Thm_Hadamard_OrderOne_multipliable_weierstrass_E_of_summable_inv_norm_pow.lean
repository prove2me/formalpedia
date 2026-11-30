-- Prove2me | Theorems.hex_46.hex_74.Thm_Hadamard_OrderOne_multipliable_weierstrass_E_of_summable_inv_norm_pow
-- name    : Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:34:05.9088+00:00
-- url     : https://prove2.me/theorems/467487bb-2aed-4405-8900-4783ab32dca6
-- title:
--   Order One: multipliable weierstrass E of summable inv norm pow
-- statement:
--   **Rank-`p` analogue of `multipliable_weierstrass_E_one_of_summable_inv_norm_sq`.**
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/MultipliableFactors.lean#L197-L208
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/MultipliableFactors.lean#L197-L208

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
    {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    Multipliable (fun i : ι => weierstrass_E p (s / z i)) := by sorry
