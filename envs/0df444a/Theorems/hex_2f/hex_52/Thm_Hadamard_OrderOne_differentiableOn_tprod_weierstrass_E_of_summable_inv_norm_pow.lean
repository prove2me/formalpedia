-- Prove2me | Theorems.hex_2f.hex_52.Thm_Hadamard_OrderOne_differentiableOn_tprod_weierstrass_E_of_summable_inv_norm_pow
-- name    : Hadamard.OrderOne.differentiableOn_tprod_weierstrass_E_of_summable_inv_norm_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:04:44.502929+00:00
-- url     : https://prove2.me/theorems/2f52eb3f-36e2-4c21-8fcf-a0211bdfb5d7
-- title:
--   Order One: differentiable On tprod weierstrass E of summable inv norm pow
-- statement:
--   **Rank-`p` analogue of `differentiableOn_tprod_weierstrass_E_one_of_summable_inv_norm_sq`.**
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LocallyUniformProduct.lean#L241-L274
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LocallyUniformProduct.lean#L241-L274

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.differentiableOn_tprod_weierstrass_E_of_summable_inv_norm_pow
    {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ (p + 1))) :
    DifferentiableOn ℂ (fun w : ℂ => ∏' i : ι, weierstrass_E p (w / z i)) (Set.univ : Set ℂ) := by sorry
