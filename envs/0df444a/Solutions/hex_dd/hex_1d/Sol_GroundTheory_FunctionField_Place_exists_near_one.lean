-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.exists_near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:13:28.941557+00:00
-- url     : https://prove2.me/submissions/0b9d805e-db9d-469b-b1f1-bbba9021bc28

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Theorems.hex_ad.hex_39.Thm_GroundTheory_FunctionField_Place_valuation_le_exp_iff
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_FunctionField_Place_ord_neg
import Theorems.hex_ec.hex_c5.Thm_GroundTheory_FunctionField_Place_ord_add_of_lt
import Theorems.hex_99.hex_f3.Thm_GroundTheory_FunctionField_Place_exists_ord_pos_forall_ord_neg
import Theorems.hex_32.hex_1d.Thm_GroundTheory_FunctionField_Place_ord_div
import Theorems.hex_eb.hex_0b.Thm_GroundTheory_FunctionField_Place_ord_inv
import Theorems.hex_a7.hex_c1.Thm_GroundTheory_FunctionField_Place_ord_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open GroundTheory.FunctionField.Place
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (v : Place k K) (S : Finset (Place k K)) (hv : v ∉ S) (n : ℤ) :
    ∃ e : K, v.valuation (e - 1) ≤ WithZero.exp (-n) ∧
      ∀ w ∈ S, w.valuation e ≤ WithZero.exp (-n) := by
  obtain ⟨u, hu0, huv, huS⟩ := v.exists_ord_pos_forall_ord_neg S hv
  set s : ℕ := n.toNat + 1 with hs
  have hsn : n ≤ (s : ℤ) := by rw [hs]; push_cast; omega
  have hs1 : (1 : ℤ) ≤ s := by rw [hs]; push_cast; omega
  have ha0 : u ^ s ≠ 0 := pow_ne_zero _ hu0
  have hord : ∀ w : Place k K, w.ord (u ^ s) = s * w.ord u := fun w => w.ord_pow u s
  have hv1 := v.ord_add_of_lt one_ne_zero ha0 (by rw [hord, ord_one]; exact mul_pos (by omega) huv)
  refine ⟨(1 + u ^ s)⁻¹, ?_, ?_⟩
  · have heq : (1 + u ^ s)⁻¹ - 1 = -(u ^ s) / (1 + u ^ s) := by
      field_simp [hv1.1]
      ring
    have hne : -(u ^ s) / (1 + u ^ s) ≠ 0 := div_ne_zero (neg_ne_zero.2 ha0) hv1.1
    rw [heq, v.valuation_le_exp_iff hne, v.ord_div (neg_ne_zero.2 ha0) hv1.1, ord_neg, hv1.2,
      ord_one, hord]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ v.ord u by omega) (show (0 : ℤ) ≤ s by omega)
    omega
  · intro w hw
    have hw1 := w.ord_add_of_lt ha0 one_ne_zero (by
      rw [hord, ord_one]; exact mul_neg_of_pos_of_neg (by omega) (huS w hw))
    rw [add_comm] at hw1
    rw [w.valuation_le_exp_iff (inv_ne_zero hw1.1), ord_inv, hw1.2, hord]
    have := mul_le_mul_of_nonneg_left (show w.ord u ≤ -1 by have := huS w hw; omega)
      (show (0 : ℤ) ≤ s by omega)
    omega
end GroundTheory.FunctionField.Place
