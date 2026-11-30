-- Prove2me | solution 1 for N4Code.r2_case14_ha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:31.337145+00:00
-- url     : https://prove2.me/submissions/7d0ef27e-622c-4750-9d66-6de0cd31abe5

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_c1.hex_24.Thm_N4Code_even_add_two_iff

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {a b c k : ℕ} (hk : 1 ≤ k) (hcb : c ≤ b) (hba : b ≤ a)
    (hsum : a + b + c = k + k + (k - 1)) (hpar4 : SameParity a b (c + 1))
    (hsp : 2 ≤ a - c) : c + 4 ≤ a := by
  by_cases h2 : a = c + 2
  · exfalso
    have ha1c : Even a ↔ Even (c + 1) := hpar4.1.trans hpar4.2
    have hodd : ¬ (Even a ↔ Even c) := by
      have h' : Even a ↔ ¬ Even c := by
        rw [Nat.even_add_one] at ha1c
        exact ha1c
      tauto
    exact hodd (by rw [h2]; exact even_add_two_iff c)
  · by_cases h3 : a = c + 3
    · exfalso
      have hb1c : Even b ↔ Even (c + 1) := hpar4.2
      have hparbc : ¬ (Even b ↔ Even c) := by
        have h' : Even b ↔ ¬ Even c := by
          rw [Nat.even_add_one] at hb1c
          exact hb1c
        tauto
      have hcand : b = c + 1 ∨ b = c + 3 := by
        have hcands : b = c ∨ b = c + 1 ∨ b = c + 2 ∨ b = c + 3 := by omega
        rcases hcands with hb0 | hb1 | hb2 | hb3
        · exfalso
          exact hparbc (by rw [hb0])
        · exact Or.inl hb1
        · exfalso
          exact hparbc (by rw [hb2]; exact even_add_two_iff c)
        · exact Or.inr hb3
      rcases hcand with hb1 | hb3
      · have : 3 * c + 4 = 3 * k - 1 := by
          rw [h3, hb1] at hsum
          have hn' : k + k + (k - 1) = 3 * k - 1 := by omega
          omega
        omega
      · have : 3 * c + 6 = 3 * k - 1 := by
          rw [h3, hb3] at hsum
          have hn' : k + k + (k - 1) = 3 * k - 1 := by omega
          omega
        omega
    · omega
end N4Code
