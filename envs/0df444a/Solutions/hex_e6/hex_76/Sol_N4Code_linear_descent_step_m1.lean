-- Prove2me | solution 1 for N4Code.linear_descent_step_m1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:18.53414+00:00
-- url     : https://prove2.me/submissions/4d9efc73-5d8b-4735-9337-a33ee9d85cdc

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_c1.hex_24.Thm_N4Code_even_add_two_iff
import Theorems.hex_8c.hex_c8.Thm_N4Code_linear_compare
import Theorems.hex_93.hex_f6.Thm_N4Code_linCode_m1_transport
import Theorems.hex_b0.hex_2a.Thm_N4Code_spread_decrease_m1

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n a b c : ℕ}
    (hsorted : c ≤ b ∧ b ≤ a) (hsum : a + b + c = n) (hspread : 2 ≤ a - c)
    (hpar : SameParity a b c ∨ SameParity (a + 1) b c) :
    ∃ a' c' : ℕ, ∃ hsum' : a' + b + c' = n,
      max a' (max b c') - min a' (min b c') < a - c ∧
        UniversalStrictBetter (linCode a' b c' hsum') (linCode a b c hsum) := by
  have hcb : c ≤ b := hsorted.1
  have hba : b ≤ a := hsorted.2
  have ha1 : 1 ≤ a := by omega
  have hsum1 : (a - 1) + b + (c + 1) = n := by
    calc
      (a - 1) + b + (c + 1) = a + b + c := by omega
      _ = n := hsum
  rcases hpar with hpar1 | hpar2
  · -- case 1-1
    refine ⟨a - 1, c + 1, hsum1, ?_, ?_⟩
    · exact spread_decrease_m1 hcb hba hspread
    · have hpar' : SameParity a c b := ⟨hpar1.1.trans hpar1.2, hpar1.2.symm⟩
      have hcmp := (linear_compare a c b (by omega : 0 < a)).2.1 hpar'
      exact linCode_m1_transport ha1 hsum hsum1 (hcmp.2 (by omega : 2 ≤ a))
  · -- case 1-2
    refine ⟨a - 1, c + 1, hsum1, ?_, ?_⟩
    · exact spread_decrease_m1 hcb hba hspread
    · have hpar' : SameParity (a - 1) c b := by
        have h1 : Even (a - 1) ↔ Even (a + 1) := by
          have : a + 1 = (a - 1) + 2 := by omega
          rw [this]
          exact (even_add_two_iff (a - 1)).symm
        constructor
        · exact h1.trans (hpar2.1.trans hpar2.2)
        · exact hpar2.2.symm
      have hcmp := (linear_compare a c b (by omega : 0 < a)).2.2
        (by omega : c ≤ a) (by omega : c ≤ b) hpar'
      exact linCode_m1_transport ha1 hsum hsum1 (hcmp.2 (by omega : a > c + 1))
end N4Code
