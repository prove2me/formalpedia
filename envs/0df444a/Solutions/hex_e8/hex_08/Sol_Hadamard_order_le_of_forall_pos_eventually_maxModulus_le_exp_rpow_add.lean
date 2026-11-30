-- Prove2me | solution 1 for Hadamard.order_le_of_forall_pos_eventually_maxModulus_le_exp_rpow_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:56:05.742792+00:00
-- url     : https://prove2.me/submissions/e2caeb88-3f39-4ce0-96fa-e10d8833555c

import Mathlib.Order.LiminfLimsup
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Theorems.hex_63.hex_b7.Thm_Hadamard_order_le_of_eventually_maxModulus_le_exp_rpow

set_option autoImplicit false
open Hadamard
open Complex Real Filter
namespace Hadamard
theorem _root_.solution
    (f : ℂ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f)
    (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ Real.exp (r ^ (ρ + ε))) :
    order f ≤ ρ := by
  refine _root_.le_of_forall_pos_le_add ?_
  intro ε hε
  have hρ' : 0 ≤ ρ + ε := add_nonneg hρ (le_of_lt hε)
  exact
    order_le_of_eventually_maxModulus_le_exp_rpow (f := f) (ρ := ρ + ε) (hρ := hρ') (hf := hf)
      (h := h ε hε)
end Hadamard
