-- Prove2me | Theorems.hex_10.hex_37.Thm_Hadamard_OrderOne_summable_analyticOrderNatAt_div_norm_pow_of_order_le
-- name    : Hadamard.OrderOne.summable_analyticOrderNatAt_div_norm_pow_of_order_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:15:34.234665+00:00
-- url     : https://prove2.me/theorems/10373587-d1ae-44b7-96e4-d8a156b819e9
-- title:
--   Order One: summable analytic Order Nat At div norm pow of order le
-- statement:
--   **Summability of `∑ ord_ρ(f) / ‖ρ‖^(p+1)` from `order f ≤ lam`** where
--   `p = ⌊lam⌋₊`.
--
--   This is the general-order analogue of
--   `summable_analyticOrderNatAt_div_norm_sq_of_order_le_one`: given
--   `order f ≤ lam`, the multiplicity-weighted sum converges at the exponent
--   `⌊lam⌋₊ + 1` (which is strictly greater than `lam`, giving a geometric decay
--   ratio `< 1`).
--
--   The proof is the same dyadic shell argument as the order-1 version, but
--   with:
--   * `εcount := (p + 1 - lam) / 2` in place of `εcount := 1/2`, ensuring
--     `lam + εcount < p + 1` so that `q := 2 ^ ((lam + εcount) - (p + 1))` is in
--     `(0, 1)`;
--   * the exponent `p + 1` in place of `2`;
--   * the generalized weighted counting bound
--     `sum_multiplicity_zeros_le_rpow_of_order_le` in place of
--     `sum_multiplicity_zeros_le_rpow`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/SummabilityMultiplicity.lean#L655-L1174
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/SummabilityMultiplicity.lean#L655-L1174

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Complex Filter Metric MeromorphicOn Real
open Hadamard.OrderOne

theorem Hadamard.OrderOne.summable_analyticOrderNatAt_div_norm_pow_of_order_le
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f)
    {lam : ℝ} (hlam_nonneg : 0 ≤ lam) (hf_order_le : order f ≤ lam)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    Summable (fun ρ : Z.Zero =>
      (analyticOrderNatAt f (Z.z ρ) : ℝ) / ‖Z.z ρ‖ ^ (Nat.floor lam + 1)) := by sorry
