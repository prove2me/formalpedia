-- Prove2me | solution 1 for N4Code.r2_case13_ha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:22.844028+00:00
-- url     : https://prove2.me/submissions/c26a9e3a-d23d-4c9e-a2d2-2a403f58adf3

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
    (hsum : a + b + c = k + k + (k - 1)) (hpar3 : SameParity a (b + 1) c)
    (hsp : 2 ≤ a - c) : c + 3 ≤ a := by
  have ha2 : c + 2 ≤ a := by omega
  by_cases h2 : a = c + 2
  · exfalso
    have hb1c : Even (b + 1) ↔ Even c := hpar3.2
    have hparbc : ¬ (Even b ↔ Even c) := by
      have h' : ¬ Even b ↔ Even c := by
        rw [Nat.even_add_one] at hb1c
        exact hb1c
      tauto
    have hb : b = c + 1 := by
      have hcands : b = c ∨ b = c + 1 ∨ b = c + 2 := by omega
      rcases hcands with hb0 | hb1 | hb2
      · exfalso
        exact hparbc (by rw [hb0])
      · exact hb1
      · exfalso
        exact hparbc (by rw [hb2]; exact even_add_two_iff c)
    have : 3 * c + 3 = 3 * k - 1 := by
      rw [h2, hb] at hsum
      have hn' : k + k + (k - 1) = 3 * k - 1 := by omega
      omega
    omega
  · omega
end N4Code
