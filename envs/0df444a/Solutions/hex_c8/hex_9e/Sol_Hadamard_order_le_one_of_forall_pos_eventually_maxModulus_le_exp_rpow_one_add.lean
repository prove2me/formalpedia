-- Prove2me | solution 1 for Hadamard.order_le_one_of_forall_pos_eventually_maxModulus_le_exp_rpow_one_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:49.438545+00:00
-- url     : https://prove2.me/submissions/d8543287-1725-4979-b237-15e8852f85bb

import Mathlib.Order.LiminfLimsup
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Theorems.hex_e8.hex_08.Thm_Hadamard_order_le_of_forall_pos_eventually_maxModulus_le_exp_rpow_add
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Hadamard
open Complex Real Filter
namespace Hadamard
theorem _root_.solution
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ Real.exp (r ^ (1 + ε))) :
    order f ≤ 1 := by
  simpa using
    (order_le_of_forall_pos_eventually_maxModulus_le_exp_rpow_add (f := f) (ρ := 1) (hρ := by
      norm_num) (hf := hf) (h := h))
end Hadamard
