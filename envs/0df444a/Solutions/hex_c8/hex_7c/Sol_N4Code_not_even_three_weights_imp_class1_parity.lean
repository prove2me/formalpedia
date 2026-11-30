-- Prove2me | solution 1 for N4Code.not_even_three_weights_imp_class1_parity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:58.8868+00:00
-- url     : https://prove2.me/submissions/6a215361-7801-414d-8f20-5cf64a98ac17

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_73.hex_5a.Thm_N4Code_even_of_even_of_even_add
import Theorems.hex_bb.hex_a5.Thm_N4Code_odd_of_even_add_odd

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (c1 c3 c5 c6 : ℕ)
    (hnA : ¬ Even (c1 + c3 + c5)) (hnB : ¬ Even (c1 + c5 + c6)) (hnC : ¬ Even (c1 + c3 + c6)) :
    Odd c1 ∧ ((Even c3 ∧ Even c5 ∧ Even c6) ∨ (Odd c3 ∧ Odd c5 ∧ Odd c6)) := by
  have hAo : Odd (c1 + c3 + c5) := Nat.not_even_iff_odd.mp hnA
  have hBo : Odd (c1 + c5 + c6) := Nat.not_even_iff_odd.mp hnB
  have hCo : Odd (c1 + c3 + c6) := Nat.not_even_iff_odd.mp hnC
  have hA : (Odd c1 ↔ Even (c3 + c5)) := (Nat.odd_add (m := c1) (n := c3 + c5)).mp (by simpa [Nat.add_assoc] using hAo)
  have hB : (Odd c1 ↔ Even (c5 + c6)) := (Nat.odd_add (m := c1) (n := c5 + c6)).mp (by simpa [Nat.add_assoc] using hBo)
  have hC : (Odd c1 ↔ Even (c3 + c6)) := (Nat.odd_add (m := c1) (n := c3 + c6)).mp (by simpa [Nat.add_assoc] using hCo)
  have hc1 : Odd c1 := by
    by_contra hnot
    have h35o : Odd (c3 + c5) := Nat.not_even_iff_odd.mp ((hA.not).mp hnot)
    have h56o : Odd (c5 + c6) := Nat.not_even_iff_odd.mp ((hB.not).mp hnot)
    have h36o : Odd (c3 + c6) := Nat.not_even_iff_odd.mp ((hC.not).mp hnot)
    rcases h35o with ⟨a, ha⟩
    rcases h56o with ⟨b, hb⟩
    rcases h36o with ⟨d, hd⟩
    omega
  constructor
  · exact hc1
  · have h35 : Even (c3 + c5) := hA.mp hc1
    have h56 : Even (c5 + c6) := hB.mp hc1
    have h36 : Even (c3 + c6) := hC.mp hc1
    by_cases h3 : Even c3
    · have h5 : Even c5 := even_of_even_of_even_add h35 h3
      have h6 : Even c6 := even_of_even_of_even_add h56 h5
      exact Or.inl ⟨h3, h5, h6⟩
    · have h3o : Odd c3 := Nat.not_even_iff_odd.mp h3
      have h5o : Odd c5 := odd_of_even_add_odd h35 h3o
      have h6o : Odd c6 := odd_of_even_add_odd h56 h5o
      exact Or.inr ⟨h3o, h5o, h6o⟩
end N4Code
