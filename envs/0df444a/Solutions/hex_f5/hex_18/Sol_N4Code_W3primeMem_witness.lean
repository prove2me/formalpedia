-- Prove2me | solution 1 for N4Code.W3primeMem_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:15:45.702234+00:00
-- url     : https://prove2.me/submissions/d63345f1-795d-4aed-8b3f-59a947680c14

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_9b.hex_f7.Thm_N4Code_Even_add_of_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (h6 : 2 ≤ count C 6) (hd : n + 1 ≤ count C 6 + 2 * d) :
    W3primeMem C d ((count C 3 + count C 6) / 2) (count C 6 / 2) := by
  unfold W3primeMem
  have hsum_even : Even (count C 3 + count C 6) := Even_add_of_iff hpar36
  rcases hsum_even with ⟨k, hk⟩
  have hk2 : count C 3 + count C 6 = 2 * k := by omega
  have hdiv_sum : (count C 3 + count C 6) / 2 = k := by
    rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
  by_cases h6e : Even (count C 6)
  · rcases h6e with ⟨m, hm⟩
    have hm2 : count C 6 = 2 * m := by omega
    have hdiv6 : count C 6 / 2 = m := by
      rw [hm2, Nat.mul_div_right m (by decide : 0 < 2)]
    rw [hdiv_sum, hdiv6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have ho6 : Odd (count C 6) := Nat.not_even_iff_odd.mp h6e
    rcases ho6 with ⟨m, hm⟩
    have hm2 : count C 6 = 2 * m + 1 := by omega
    have hdiv6 : count C 6 / 2 = m := by omega
    rw [hdiv_sum, hdiv6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
end N4Code
