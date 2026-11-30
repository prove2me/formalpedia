-- Prove2me | solution 1 for N4Code.sum_ite_and_eq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:29.209288+00:00
-- url     : https://prove2.me/submissions/33a49687-2f9e-467f-a292-7bddef577476

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_f5.hex_dd.Thm_N4Code_sum_ite_eq_le

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {d B : ℕ} (P : Prop) [Decidable P] (X : ℕ) (hX : 1 ≤ X) :
    (∑ i ∈ Finset.Icc 1 d, if P ∧ X = i then B else 0) = if P ∧ X ≤ d then B else 0 := by
  by_cases hP : P
  · calc
      (∑ i ∈ Finset.Icc 1 d, if P ∧ X = i then B else 0)
          = ∑ i ∈ Finset.Icc 1 d, if X = i then B else 0 := by
              apply Finset.sum_congr rfl
              intro i hi
              simp [hP]
      _ = if X ≤ d then B else 0 := sum_ite_eq_le (B := B) (X := X) hX
      _ = if P ∧ X ≤ d then B else 0 := by simp [hP]
  · simp [hP]
end N4Code
