-- Prove2me | solution 1 for N4Code.same_parity_3_5p_6_implies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:54.275163+00:00
-- url     : https://prove2.me/submissions/4bbe1eb9-ed5e-408c-869d-e7575dbe6a06

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (h : SameParity n3 (n5 + 1) n6) :
    (Even n3 ↔ Even n6) ∧ Odd (n5 + n6) := by
  rcases h with ⟨h1, h2⟩
  have h36 : Even n3 ↔ Even n6 := h1.trans h2
  have hodd56 : Odd n5 ↔ Even n6 := by
    simpa [Nat.even_add_one] using h2
  have hn56 : ¬ (Even n5 ↔ Even n6) := by
    intro he56
    by_cases hn5 : Even n5
    · have ho5 : Odd n5 := hodd56.mpr (he56.mp hn5)
      exact (Nat.not_even_iff_odd.mpr ho5) hn5
    · have ho5 : Odd n5 := Nat.not_even_iff_odd.mp hn5
      have he6 : Even n6 := hodd56.mp ho5
      exact hn5 (he56.mpr he6)
  have hodd : Odd (n5 + n6) := by
    rw [← Nat.not_even_iff_odd]
    intro he
    exact hn56 (Nat.even_add.mp he)
  exact ⟨h36, hodd⟩
end N4Code
