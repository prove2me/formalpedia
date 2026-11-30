-- Prove2me | solution 1 for Hadamard.OrderOne.tprod_weierstrass_E_one_div_ne_zero_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:43.871557+00:00
-- url     : https://prove2.me/submissions/797ba174-5780-4038-90a1-f5425132145b

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Theorems.hex_e1.hex_69.Thm_Hadamard_OrderOne_weierstrass_E_one_div_ne_zero
import Theorems.hex_76.hex_81.Thm_Hadamard_OrderOne_summable_norm_weierstrass_E_one_sub_one_of_summable_inv_norm_sq
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ 2))
    (x : ℂ) (hx : ∀ i, x ≠ z i) :
    (∏' i : ι, weierstrass_E 1 (x / z i)) ≠ 0 := by
  classical
  let f : ι → ℂ := fun i => weierstrass_E 1 (x / z i) - 1
  have hf : ∀ i, 1 + f i ≠ 0 := by
    intro i
    have : weierstrass_E 1 (x / z i) ≠ 0 :=
      weierstrass_E_one_div_ne_zero (a := z i) (x := x) (hz0 i) (hx i)
    simpa [f, add_assoc, sub_eq_add_neg] using this
  have hsum : Summable fun i : ι => ‖f i‖ := by
    simpa [f] using
      summable_norm_weierstrass_E_one_sub_one_of_summable_inv_norm_sq (z := z) hz0 h x
  have hnez := tprod_one_add_ne_zero_of_summable (f := f) hf hsum
  simpa [f, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hnez
end Hadamard.OrderOne
