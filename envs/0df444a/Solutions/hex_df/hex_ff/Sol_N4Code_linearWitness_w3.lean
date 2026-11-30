-- Prove2me | solution 1 for N4Code.linearWitness_w3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:57.801363+00:00
-- url     : https://prove2.me/submissions/8f0bdbe5-576e-40ef-9177-da5d7dc25f79

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_a1.hex_2e.Thm_N4Code_linear_fiber_3
import Theorems.hex_d5.hex_ab.Thm_N4Code_card_fin_lt
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} {a b c : ℕ} (ha : a ≤ n3) :
    w_i (linearCode n3 n5 n6) 3 (linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c) = a := by
  rw [w_i_eq_card_onesOn]
  unfold onesOn
  rw [linear_fiber_3]
  have hbij : ((Finset.univ : Finset (Fin (n3 + n5 + n6))).filter
      (fun u => u.val < n3)).filter
        (fun u => linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c u = true) =
      (Finset.univ : Finset (Fin (n3 + n5 + n6))).filter (fun u => u.val < a) := by
    ext u
    simp [linearWitness]
    constructor
    · intro h
      rcases h with ⟨h1, h2⟩
      rcases h2 with h2 | h2 | h2
      · exact h2
      · omega
      · omega
    · intro h
      exact ⟨by omega, Or.inl h⟩
  rw [hbij]
  exact card_fin_lt (m := a) (n := n3 + n5 + n6) (by omega)
end N4Code
