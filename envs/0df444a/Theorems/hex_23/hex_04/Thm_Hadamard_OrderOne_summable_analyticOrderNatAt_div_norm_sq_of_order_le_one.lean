-- Prove2me | Theorems.hex_23.hex_04.Thm_Hadamard_OrderOne_summable_analyticOrderNatAt_div_norm_sq_of_order_le_one
-- name    : Hadamard.OrderOne.summable_analyticOrderNatAt_div_norm_sq_of_order_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:15:25.953094+00:00
-- url     : https://prove2.me/theorems/23047451-bbb0-420c-94f4-e33808bad98e
-- title:
--   Order One: summable analytic Order Nat At div norm sq of order le one
-- statement:
--   The Order One construction uses the summable analytic Order Nat At div norm sq of order le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/SummabilityMultiplicity.lean#L90-L633
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/SummabilityMultiplicity.lean#L90-L633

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

theorem Hadamard.OrderOne.summable_analyticOrderNatAt_div_norm_sq_of_order_le_one
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) (hf_order_le : order f ≤ 1)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    Summable (fun ρ : Z.Zero => (analyticOrderNatAt f (Z.z ρ) : ℝ) / ‖Z.z ρ‖ ^ 2) := by sorry
