-- Prove2me | solution 1 for FactorialHypergraph.card_goodSet_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:13:20.138118+00:00
-- url     : https://prove2.me/submissions/49d6c7cd-6d57-4f87-b9a3-65f9856a7c2a

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Theorems.hex_bb.hex_a8.Thm_FactorialHypergraph_exists_progression
import Theorems.hex_2c.hex_3e.Thm_FactorialHypergraph_CoveringSystem_modulus_pos
import Theorems.hex_af.hex_1b.Thm_FactorialHypergraph_RainbowCover_modulus_pos


set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
theorem _root_.solution (hL : 3 ≤ L) (C : RainbowCover L) (m : ℕ)
    (hm : 2 * L.factorial + 2 * (C.modulus * primorial L)
        + m * (C.modulus * primorial L) ≤ (L + 1).factorial) :
    m ≤ (goodSet L).card := by
  classical
  obtain ⟨base, hb1, hb2, hb3⟩ := exists_progression hL C
  set P : ℕ := C.modulus * primorial L with hP
  have hPpos : 0 < P := Nat.mul_pos C.modulus_pos (primorial_pos L)
  have := Finset.card_le_card_of_injOn (f := fun j => base + j * P)
    (s := Finset.range m) (t := goodSet L) ?_ ?_
  · simpa using this
  · intro j hj
    refine hb3 j ?_
    have hjm : j ≤ m := le_of_lt (Finset.mem_range.mp hj)
    have hjP : j * P ≤ m * P := Nat.mul_le_mul_right _ hjm
    calc base + j * P ≤ (2 * L.factorial + 2 * P) + m * P :=
          Nat.add_le_add hb2 hjP
      _ ≤ (L + 1).factorial := hm
  · intro x _ y _ hxy
    simp only at hxy
    have hxy' : x * P = y * P := Nat.add_left_cancel hxy
    exact Nat.eq_of_mul_eq_mul_right hPpos hxy'
end FactorialHypergraph
