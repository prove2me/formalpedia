-- Prove2me | solution 1 for N4Code.class2_parity_of_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:00.619637+00:00
-- url     : https://prove2.me/submissions/7f1875a1-df92-415b-a7de-bd575fbbf14a

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (c1 c3 c5 c6 : ℕ)
    (hw03 : Odd (c3 + c6)) (hw13 : Odd (c3 + c5)) (hw24 : Even (c1 + c5 + c6)) :
    Even c1 ∧ ((Even c3 ∧ Odd c5 ∧ Odd c6) ∨ (Odd c3 ∧ Even c5 ∧ Even c6)) := by
  rcases hw03 with ⟨a, ha⟩
  rcases hw13 with ⟨b, hb⟩
  rcases hw24 with ⟨d, hd⟩
  by_cases h3 : Even c3
  · obtain ⟨e, he⟩ := h3
    have hc6o : Odd c6 := ⟨a - e, by omega⟩
    have hc5o : Odd c5 := ⟨b - e, by omega⟩
    have hc1e : Even c1 := ⟨d - (a - e) - (b - e) - 1, by omega⟩
    exact ⟨hc1e, Or.inl ⟨⟨e, he⟩, hc5o, hc6o⟩⟩
  · have h3o : Odd c3 := Nat.not_even_iff_odd.mp h3
    obtain ⟨e, he⟩ := h3o
    have hc6e : Even c6 := ⟨a - e, by omega⟩
    have hc5e : Even c5 := ⟨b - e, by omega⟩
    have hc1e : Even c1 := ⟨d - (a - e) - (b - e), by omega⟩
    exact ⟨hc1e, Or.inr ⟨⟨e, he⟩, hc5e, hc6e⟩⟩
end N4Code
